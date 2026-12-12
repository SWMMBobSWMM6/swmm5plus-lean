import Swmm5Plus.Momentum
import Swmm5Plus.Interp
/-!
# Junction main element: the head step and the conservation fix

**Head step.** `lljunction_main_dHcompute` (junction_lowlevel.f90 1769-1880) solves one
linearised storage balance for the junction head change:
```fortran
if (Qnet == zeroR) then ; Qstorage = zeroR ; dH = zeroR ; return ; end if
dQdHstorage = elemSR(JMidx,esr_JM_Present_PlanArea) / setting%Time%Hydraulics%Dt
...
dQdHbranches = lljunction_main_sumBranches(JMidx,esr_JB_dQdHjm, elemSR)
divisor =  dQdHstorage -  dQdHbranches - dQdHoverflow
if (abs(divisor) > localEpsilon ) then ; dH = Qnet / divisor ; else ; dH = zeroR ; end if
```
* `dH_balance`: `dH` satisfies `(A/dt)·dH = Qnet + (Σ s·dQ/dH + dQov/dH)·dH` exactly.
* Every branch and overflow derivative the code builds has the stabilising sign:
  `branch_up_term_nonpos`, `branch_dn_term_nonpos` (junction_lowlevel.f90 lljunction_branch_dQdH),
  `overflow_dQdH_nonpos` (lljunction_main_dQdHoverflow).
* `dH_sign_bound`: with those signs the head moves the way `Qnet` says, and never more than
  the pure-storage rise `Qnet·dt/A`. The branches and the overflow can only damp it.

**Conservation fix.** `lljunction_conservation_fix` (junction_lowlevel.f90 1395-1731) spreads
the residual `r = Σ s·Q + Qov − Qstorage + Qlat` over the adjustable branches, the overflow and
the storage in proportion to their areas, with `D = Ain + Aout + Astorage`:
```fortran
dQ(kk) = - resid * real(branchsign(kk),8) * areaQ(kk) / (Ain + Aout + Astorage)
dQoverflow =  - resid * AoutOverflow / (Ain + Aout + Astorage)      ! (AinPonded when ponding)
Qstorage = Qstorage + resid *  Astorage / (Ain + Aout + Astorage)
```
* `conservation_fix_exact`: in exact arithmetic the new residual is exactly zero, for any
  number of branches and any areas, provided `D ≠ 0`. The `abs(resid) > 1e-6` crash check at the
  end of the routine can only fire through rounding or a nearly-zero `D`.
* `overflow_reset_residual`: when the overflow would change sign, the code sets it to zero and
  carries `resid − Qoverflow` into the repeat pass. That is exactly the residual of the state
  with zero overflow, so the second pass is again exact.
* `storage_recompute_consistent`: `junction_mass_conservation` then recomputes
  `Qstorage = Σ s·Q + Qov + Qlat` (junction_elements.f90). After an exact fix this reproduces the
  fixed `Qstorage` exactly.
-/
namespace Swmm5Plus

/-! ## Head step -/

/-- junction_lowlevel.f90 1793-1798 and 1836-1843 (the `Qnet == 0` early exit included). -/
def jmDH (eps Qnet dQdHst dQdHb dQdHov : Rat) : Rat :=
  if Qnet = 0 then 0
  else
    let divisor := dQdHst - dQdHb - dQdHov
    if absR divisor > eps then Qnet / divisor else 0

theorem dH_balance (eps Qnet dQdHst dQdHb dQdHov : Rat) (he : 0 ≤ eps)
    (hd : dQdHst - dQdHb - dQdHov > eps) :
    dQdHst * jmDH eps Qnet dQdHst dQdHb dQdHov
      = Qnet + (dQdHb + dQdHov) * jmDH eps Qnet dQdHst dQdHb dQdHov := by
  unfold jmDH
  by_cases hq : Qnet = 0
  · simp [hq]; grind
  · rw [if_neg hq]; dsimp only
    rw [if_pos (absR_gt_of_gt _ _ hd he)]
    have : dQdHst - dQdHb - dQdHov ≠ 0 := by grind
    grind

/-- Upstream CC-adjacent branch: `dQdH = - grav * dt * fA / (onehalf * Ladj)`, branchsign `+1`. -/
theorem branch_up_term_nonpos (g dt fA L : Rat) (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hA : 0 ≤ fA)
    (hL : 0 < L) : (1 : Rat) * (-(g * dt * fA / ((1/2) * L))) ≤ 0 := by
  have : 0 ≤ g * dt * fA / ((1/2) * L) :=
    div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg hg hdt) hA) (Rat.mul_pos (by grind) hL)
  grind

/-- Downstream CC-adjacent branch: `dQdH = + grav * dt * fA / (onehalf * Ladj)`, branchsign `-1`. -/
theorem branch_dn_term_nonpos (g dt fA L : Rat) (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hA : 0 ≤ fA)
    (hL : 0 < L) : (-1 : Rat) * (g * dt * fA / ((1/2) * L)) ≤ 0 := by
  have : 0 ≤ g * dt * fA / ((1/2) * L) :=
    div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg hg hdt) hA) (Rat.mul_pos (by grind) hL)
  grind

/-- Every case of `lljunction_main_dQdHoverflow` is `-coef * (non-negative)`
(`sqrt(...)`, `Lorifice*sqrt(...)`), or zero. -/
theorem overflow_dQdH_nonpos (coef X : Rat) (hc : 0 ≤ coef) (hX : 0 ≤ X) : -coef * X ≤ 0 := by
  have := Rat.mul_nonneg hc hX; grind

/-- With storage area `A > 0` and stabilising branch and overflow derivatives, `dH` has the sign
of `Qnet` and is no larger in size than the pure-storage step `Qnet/(A/dt)`. -/
theorem dH_sign_bound (eps Qnet dQdHst dQdHb dQdHov : Rat) (he : 0 ≤ eps)
    (hst : 0 < dQdHst) (hb : dQdHb ≤ 0) (hov : dQdHov ≤ 0) (hd : dQdHst - dQdHb - dQdHov > eps) :
    (0 ≤ Qnet → 0 ≤ jmDH eps Qnet dQdHst dQdHb dQdHov ∧
                 jmDH eps Qnet dQdHst dQdHb dQdHov ≤ Qnet / dQdHst) ∧
    (Qnet ≤ 0 → jmDH eps Qnet dQdHst dQdHb dQdHov ≤ 0 ∧
                 Qnet / dQdHst ≤ jmDH eps Qnet dQdHst dQdHb dQdHov) := by
  have hbal := dH_balance eps Qnet dQdHst dQdHb dQdHov he hd
  generalize hx : jmDH eps Qnet dQdHst dQdHb dQdHov = x at *
  have hD : 0 < dQdHst - dQdHb - dQdHov := by grind
  -- x·divisor = Qnet
  have hxD : x * (dQdHst - dQdHb - dQdHov) = Qnet := by grind
  have hq : Qnet / dQdHst * dQdHst = Qnet := by grind
  constructor
  · intro hQ
    have hx0 : 0 ≤ x := by
      rcases Rat.le_total (a := 0) (b := x) with h | h
      · exact h
      · by_cases hz : x = 0
        · grind
        · have := Rat.mul_pos (by grind : 0 < -x) hD; grind
    refine ⟨hx0, ?_⟩
    -- x·dQdHst = Qnet + (dQdHb + dQdHov)·x ≤ Qnet
    have h1 : (dQdHb + dQdHov) * x ≤ 0 := by
      have := Rat.mul_nonneg (by grind : 0 ≤ -(dQdHb + dQdHov)) hx0; grind
    have h2 : x * dQdHst ≤ Qnet / dQdHst * dQdHst := by grind
    rcases Rat.le_total (a := x) (b := Qnet / dQdHst) with h | h
    · exact h
    · have : (x - Qnet / dQdHst) * dQdHst ≤ 0 := by grind
      have := Rat.mul_nonneg (by grind : 0 ≤ x - Qnet / dQdHst) (Rat.le_of_lt hst)
      have : (x - Qnet / dQdHst) * dQdHst = 0 := by grind
      have : x - Qnet / dQdHst = 0 := by
        rcases (Rat.mul_eq_zero.mp this) with h' | h'
        · exact h'
        · grind
      grind
  · intro hQ
    have hx0 : x ≤ 0 := by
      rcases Rat.le_total (a := x) (b := 0) with h | h
      · exact h
      · by_cases hz : x = 0
        · grind
        · have := Rat.mul_pos (by grind : 0 < x) hD; grind
    refine ⟨hx0, ?_⟩
    have h1 : 0 ≤ (dQdHb + dQdHov) * x := by
      have := Rat.mul_nonneg (by grind : 0 ≤ -(dQdHb + dQdHov)) (by grind : 0 ≤ -x); grind
    rcases Rat.le_total (a := Qnet / dQdHst) (b := x) with h | h
    · exact h
    · have := Rat.mul_nonneg (by grind : 0 ≤ Qnet / dQdHst - x) (Rat.le_of_lt hst)
      have : (Qnet / dQdHst - x) * dQdHst = 0 := by grind
      have : Qnet / dQdHst - x = 0 := by
        rcases (Rat.mul_eq_zero.mp this) with h' | h'
        · exact h'
        · grind
      grind

/-! ## Conservation fix -/

/-- One junction branch: `branchsign(kk)`, `elemR(JMidx+kk,er_Flowrate)`, `areaQ(kk)`, `bFixYN(kk)`. -/
structure Branch where
  s : Rat
  q : Rat
  a : Rat
  fix : Bool

def sumSQ : List Branch → Rat
  | [] => 0
  | b :: bs => b.s * b.q + sumSQ bs

def sumA : List Branch → Rat
  | [] => 0
  | b :: bs => b.a + sumA bs

/-- `lljunction_conservation_residual` (junction_lowlevel.f90 1745-1749). -/
def jmResid (bs : List Branch) (Qov Qst Qlat : Rat) : Rat := sumSQ bs + Qov - Qst + Qlat


def applyFix (r D : Rat) (bs : List Branch) : List Branch :=
  bs.map fun b => { b with q := if b.fix then b.q + (-r * b.s * b.a / D) else b.q }

theorem sumSQ_applyFix (r D : Rat) (bs : List Branch)
    (hs : ∀ b ∈ bs, b.s * b.s = 1) (ha : ∀ b ∈ bs, b.fix = false → b.a = 0) :
    sumSQ (applyFix r D bs) = sumSQ bs - r * sumA bs / D := by
  induction bs with
  | nil => simp [applyFix, sumSQ, sumA]; grind
  | cons b bs ih =>
    have hs' : ∀ c ∈ bs, c.s * c.s = 1 := fun c h => hs c (List.mem_cons_of_mem _ h)
    have ha' : ∀ c ∈ bs, c.fix = false → c.a = 0 := fun c h => ha c (List.mem_cons_of_mem _ h)
    have ih' := ih hs' ha'
    simp only [applyFix, List.map] at ih' ⊢
    simp only [sumSQ, sumA]
    rw [ih']
    have hb := hs b (List.mem_cons_self ..)
    cases hf : b.fix
    · have := ha b (List.mem_cons_self ..) hf
      simp; rw [this]; grind
    · simp
      have : b.s * (b.q + -r * b.s * b.a / D) = b.s * b.q - r * b.a / D := by
        have e : b.s * (b.q + -r * b.s * b.a / D) = b.s * b.q - r * (b.s * b.s) * b.a / D := by
          grind
        rw [e, hb]; grind
      rw [this]; grind

/-- **The fix is exact.** `D = Ain + Aout + Astorage`, where `Ain + Aout` is the sum of the branch
areas plus the ponding or overflow area (`aOv`). After the fix the residual is exactly zero. -/
theorem conservation_fix_exact (bs : List Branch) (Qov Qst Qlat aOv aSt D : Rat)
    (hs : ∀ b ∈ bs, b.s * b.s = 1) (ha : ∀ b ∈ bs, b.fix = false → b.a = 0)
    (hDdef : D = sumA bs + aOv + aSt) (hD : D ≠ 0) :
    let r := jmResid bs Qov Qst Qlat
    jmResid (applyFix r D bs) (Qov + (-r * aOv / D)) (Qst + r * aSt / D) Qlat = 0 := by
  intro r
  unfold jmResid
  rw [sumSQ_applyFix r D bs hs ha]
  have hr : r = sumSQ bs + Qov - Qst + Qlat := rfl
  have : r * sumA bs / D + r * aOv / D + r * aSt / D = r := by
    have : r * sumA bs / D + r * aOv / D + r * aSt / D = r * (sumA bs + aOv + aSt) / D := by grind
    rw [this, ← hDdef]; grind
  grind

/-- The algebra needs only `D ≠ 0`. With every branch area and the overflow area zero the
residual goes wholly into storage and the fix is still exact. The code instead stops with
`CODE ERROR unexpected junction condition` (util_crashpoint 629784) whenever `Ain` and `Aout`
are both below `ZeroValue%Area`, even if `Astorage > 0`. -/
theorem fix_storage_only (bs : List Branch) (Qov Qst Qlat aSt : Rat)
    (hs : ∀ b ∈ bs, b.s * b.s = 1) (ha : ∀ b ∈ bs, b.a = 0) (hSt : aSt ≠ 0) :
    let r := jmResid bs Qov Qst Qlat
    jmResid (applyFix r aSt bs) (Qov + (-r * 0 / aSt)) (Qst + r * aSt / aSt) Qlat = 0 := by
  have hA : sumA bs = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [sumA]
      rw [ha b (List.mem_cons_self ..), ih (fun c h => hs c (List.mem_cons_of_mem _ h))
        (fun c h => ha c (List.mem_cons_of_mem _ h))]
      grind
  exact conservation_fix_exact bs Qov Qst Qlat 0 aSt aSt hs
    (fun b hb _ => ha b hb) (by rw [hA]; grind) hSt

/-- junction_lowlevel.f90, the overflow sign-change branch:
`resid = resid - Qoverflow ; Qoverflow = zeroR`. The carried residual is the residual of the
state with zero overflow. -/
theorem overflow_reset_residual (bs : List Branch) (Qov Qst Qlat : Rat) :
    jmResid bs Qov Qst Qlat - Qov = jmResid bs 0 Qst Qlat := by
  unfold jmResid; grind

/-- junction_elements.f90 `junction_mass_conservation`:
`Qstorage = QnetBranches + Qoverflow + Qlateral` after the fix gives back the fixed storage rate. -/
theorem storage_recompute_consistent (bs : List Branch) (Qov Qst Qlat : Rat)
    (h : jmResid bs Qov Qst Qlat = 0) : sumSQ bs + Qov + Qlat = Qst := by
  unfold jmResid at h; grind

/-- A worked junction: two inflow branches (3 and 2 m³/s), one outflow (4 m³/s), storage rate 0.5,
so the residual is 0.5 m³/s of unaccounted inflow. Areas 1, 1, 2 and storage area 4, `D = 8`.
After the fix the residual is 0. -/
example :
    let bs : List Branch := [⟨1, 3, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨-1, 4, 2, true⟩]
    let r := jmResid bs 0 (1/2) 0
    r = 1/2 ∧ jmResid (applyFix r 8 bs) 0 ((1/2) + r * 4 / 8) 0 = 0 := by
  simp [jmResid, applyFix, sumSQ]; grind

end Swmm5Plus
