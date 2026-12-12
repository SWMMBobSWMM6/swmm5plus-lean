import Swmm5Plus.Defs
/-!
# Finding: the junction drying fix scales outflows by the wrong fraction

`lljunction_main_dryingfix` (junction_lowlevel.f90 1885-1972) runs when a junction would end
the step with almost no water (`V0 + Qnet·dt < ZeroValue%Volume`, junction_elements.f90). Its
comments say it reduces the outflows so the volume ends at `10·Vzero`:
```fortran
Vdelta = elemR(JMidx,er_Volume_N0) + Qnet*dt - tenR*Vzero
if (Vdelta .ge. Vzero) return  !% No adjustment required as Volume is increasing
Qout = lljunction_main_sumBranches_InOrOutFlow (JMidx,er_Flowrate,elemR,.false.,.true.)  ! returns Qout < 0
...
if (-Qout * dt < -Vdelta) then
    Qproportion = zeroR
    ...
else
    Qproportion = Vdelta / (Qout * dt)
end if
do kk=1,max_branch_per_node
    ...
    if (branchsign(kk) * elemR(JMidx+kk,er_Flowrate) .ge. zeroR) cycle
    Qnet = Qnet - elemR(JMidx+kk,er_Flowrate)
    elemR(JMidx+kk,er_Flowrate) =  elemR(JMidx+kk,er_Flowrate) * Qproportion
    Qnet = Qnet + elemR(JMidx+kk,er_Flowrate)
end do
```
Write `A = −Qout·dt > 0` (outflow volume) and `B = −Vdelta > 0` (shortfall), with `B ≤ A`
(the `else` branch). Scaling every outflow by `p` leaves the volume `Vdelta + (1 − p)·A` above
`10·Vzero`.

* `drying_code_result`: the code's `p = B/A` leaves `A − 2B`, which is below the target
  whenever `B > A/2`, i.e. whenever more than half the outflow has to go.
* `drying_correct_fraction`: `p = 1 − B/A` (that is, `1 − Vdelta/(Qout·dt)`) lands exactly on the
  target. The two agree only at `B = A/2` (`drying_agree_iff`).
* `drying_negative_example`: 1 m³ in the junction, 3 m³/s out, no inflow, `dt = 1 s`: the code
  keeps 2 m³/s of outflow and the junction ends at −1 m³. The infeasibility test (`−Qout·dt < −Vdelta`)
  is right; only the fraction is inverted.
* `drying_qnet_bookkeeping`: the running `Qnet` is updated with `Q` instead of `branchsign·Q`. For
  a downstream branch (`branchsign = −1`, outflow `Q > 0`) the returned `Qnet` is low by `2(1 − p)Q`,
  and that `Qnet` goes straight into `lljunction_main_dHcompute`.
* `drying_flag_sticks`: `logical :: isLateraOutflow = .false.` is a declaration with an
  initialiser, which makes it `SAVE` in Fortran. The routine only ever sets it to `.true.`, so after
  the first junction with a lateral OUTflow, every later call scales the lateral INflow too.

The zero-volume clamp later books any negative volume as artificial inflow
(`Budget.clamp_books_exactly`), so the run continues and the global balance still closes, but the
water is invented.
-/
namespace Swmm5Plus

/-- `Qproportion` as coded (junction_lowlevel.f90). -/
def dryP (Vdelta Qout dt : Rat) : Rat :=
  if -Qout * dt < -Vdelta then 0 else Vdelta / (Qout * dt)

/-- Volume above `10·Vzero` after scaling all outflows (total `Qout < 0`) by `p`. -/
def dryExcess (Vdelta Qout dt p : Rat) : Rat := Vdelta - (1 - p) * Qout * dt

theorem drying_code_result (Vdelta Qout dt : Rat) (hdt : 0 < dt) (hQ : Qout < 0)
    (hfeas : ¬ (-Qout * dt < -Vdelta)) :
    dryExcess Vdelta Qout dt (dryP Vdelta Qout dt) = (-Qout * dt) - 2 * (-Vdelta) := by
  unfold dryExcess dryP
  rw [if_neg hfeas]
  have : Qout * dt ≠ 0 := by
    have := Rat.mul_pos (by grind : 0 < -Qout) hdt; grind
  grind

theorem drying_correct_fraction (Vdelta Qout dt : Rat) (hdt : 0 < dt) (hQ : Qout < 0) :
    dryExcess Vdelta Qout dt (1 - Vdelta / (Qout * dt)) = 0 := by
  unfold dryExcess
  have : Qout * dt ≠ 0 := by
    have := Rat.mul_pos (by grind : 0 < -Qout) hdt; grind
  grind

theorem drying_agree_iff (A B : Rat) : A - 2 * B = 0 ↔ B = A / 2 := by
  constructor <;> intro h <;> grind

/-- 1 m³ stored, 3 m³/s out, nothing in, `dt = 1 s`, `Vzero` taken as 0. -/
theorem drying_negative_example :
    let V0 : Rat := 1
    let Qnet : Rat := -3
    let Vdelta := V0 + Qnet * 1 - 10 * 0
    let p := dryP Vdelta (-3) 1
    p = 2/3 ∧ V0 + (Qnet - (-3) + p * (-3)) * 1 = -1 := by
  simp only [dryP]; constructor <;> (rw [if_neg (by decide +kernel)]; decide +kernel)

/-- One outflow branch with `branchsign s` and flowrate `Q`, scaled by `p`. Code update versus the
true change in `Σ branchsign·Q`. -/
theorem drying_qnet_bookkeeping (Qnet Q p : Rat) :
    let code := Qnet - Q + Q * p
    let true_ := Qnet - (-1) * Q + (-1) * (Q * p)
    code - true_ = -2 * (1 - p) * Q := by
  intro code true_; grind

/-- Upstream branches (`branchsign = +1`) are booked correctly. -/
theorem drying_qnet_upstream_ok (Qnet Q p : Rat) :
    Qnet - Q + Q * p = Qnet - 1 * Q + 1 * (Q * p) := by grind

/-- The SAVEd flag across a sequence of calls: it starts `false`, is set when a call sees a
lateral outflow, and is never cleared. -/
def flagAfter : List Rat → Bool
  | [] => false
  | qlat :: rest => flagAfter rest || decide (qlat < 0)

/-- Once any earlier call saw a lateral outflow, a call with lateral INflow `qlat > 0` still
takes the `if (isLateraOutflow)` branch and multiplies its lateral inflow by `Qproportion`. -/
theorem drying_flag_sticks (earlier : List Rat) (q : Rat) (hq : q ∈ earlier) (hneg : q < 0)
    (qlat : Rat) (_hpos : 0 < qlat) :
    flagAfter (qlat :: earlier) = true := by
  have : flagAfter earlier = true := by
    induction earlier with
    | nil => simp at hq
    | cons x xs ih =>
      simp only [flagAfter]
      rcases List.mem_cons.mp hq with h | h
      · subst h; simp [hneg]
      · rw [ih h]; simp
  simp [flagAfter, this]

end Swmm5Plus
