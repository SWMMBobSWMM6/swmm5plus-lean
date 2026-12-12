import Swmm5Plus.Continuity
/-!
# The whole-step volume budget closes exactly

SWMM5+ checks its own mass balance each step (utility.f90 502-503):
```fortran
globalDiff = volume2 - (volume1 + latInflowVolume + bcInflowVolume - bcOutflowVolume  &
                         + VolumeArtificialInflow - pondingVolume - overflowVolume )
```
This file proves `globalDiff = 0` in exact arithmetic for the step as the kernels write it:

* **Conduit/channel elements (CC)** advance in the second, conservative RK stage with
  `crk(2)·dt = dt` and the face flows stored at the end of stage 1
  (runge_kutta2.f90 309, `rk2_store_conservative_fluxes(ALL)`), `cc_is_element`.
* **Junction main elements (JM)** advance with plain `dt` from the same stored face flows,
  `+` on upstream branch faces and `−` on downstream ones, plus lateral and overflow/ponding
  (junction_elements.f90 `junction_main_volume_advance`), `jm_is_element`.
* **The zero-volume clamp** (adjust.f90 172-177, after the reset at runge_kutta2.f90 72) adds
  water only by raising a volume to `ZeroValue%Volume`, and books exactly that amount as
  `VolumeArtificialInflow` (`clamp_books_exactly`).
* `step_budget`: summed over any network, new volume = old volume
  + `dt·Σ_f Q_f·(inflow count − outflow count)` + `dt·Σ lateral` + `dt·Σ overflow` + `Σ artificial`.
  Interior faces cancel (`network_netQ`), so only boundary faces remain: that is
  `bcInflowVolume − bcOutflowVolume`.

`crk2 = 1` is what lets CC and JM elements share one face flux: with any other second-stage
coefficient the CC side would move `crk(2)·dt·Q` across a face while the JM side moved `dt·Q`
(`cc_jm_mismatch`).
-/
namespace Swmm5Plus

/-- A finite volume of either kind: inflow faces, outflow faces, old volume, lateral inflow
rate, overflow/ponding rate (negative = leaving), artificial inflow volume. -/
structure Elem where
  ins : List Nat
  outs : List Nat
  V0 : Rat
  lat : Rat
  ov : Rat
  ai : Rat

/-- The common form of every element's volume update. -/
def elemV1 (dt : Rat) (q : Nat → Rat) (e : Elem) : Rat :=
  e.V0 + dt * (elemNet q (e.ins, e.outs) + e.lat + e.ov) + e.ai

/-- A CC element in the conservative stage (rk2_lowlevel.f90 63, 92 with `crk(2) = 1`), then the
clamp's artificial inflow. -/
theorem cc_is_element (dt V0 lat ai : Rat) (q : Nat → Rat) (u d : Nat) :
    volStep crk2 dt V0 (netQ (q u) (q d) lat) + ai = elemV1 dt q ⟨[u], [d], V0, lat, 0, ai⟩ := by
  unfold volStep netQ crk2 elemV1 elemNet flowSum; simp [lsum]; grind

/-- junction_main_volume_advance, written as the code accumulates it:
`V0 + Qlat·dt`, `+ Qov·dt`, then `+ Q(uL)·dt` for each upstream branch, `− Q(dL)·dt` for each
downstream branch. -/
def jmAdvance (dt : Rat) (q : Nat → Rat) (V0 lat ov : Rat) (ups dns : List Nat) : Rat :=
  let v := V0 + lat * dt
  let v := v + ov * dt
  let v := ups.foldl (fun acc f => acc + q f * dt) v
  dns.foldl (fun acc f => acc - q f * dt) v

theorem foldl_add (q : Nat → Rat) (dt : Rat) (fs : List Nat) (v : Rat) :
    fs.foldl (fun acc f => acc + q f * dt) v = v + dt * flowSum q fs := by
  induction fs generalizing v with
  | nil => simp [flowSum, lsum]; grind
  | cons f fs ih => simp only [List.foldl]; rw [ih]; simp [flowSum, lsum]; grind

theorem foldl_sub (q : Nat → Rat) (dt : Rat) (fs : List Nat) (v : Rat) :
    fs.foldl (fun acc f => acc - q f * dt) v = v - dt * flowSum q fs := by
  induction fs generalizing v with
  | nil => simp [flowSum, lsum]; grind
  | cons f fs ih => simp only [List.foldl]; rw [ih]; simp [flowSum, lsum]; grind

theorem jm_is_element (dt V0 lat ov ai : Rat) (q : Nat → Rat) (ups dns : List Nat) :
    jmAdvance dt q V0 lat ov ups dns + ai = elemV1 dt q ⟨ups, dns, V0, lat, ov, ai⟩ := by
  unfold jmAdvance elemV1 elemNet; dsimp only
  rw [foldl_sub, foldl_add]; grind

/-- With `crk(2) = c` the CC side of a face moves `c·dt·Q`, the JM side `dt·Q`; they agree only
when `c = 1` (or nothing flows). -/
theorem cc_jm_mismatch (c dt Q : Rat) (hdt : dt ≠ 0) (hQ : Q ≠ 0) :
    c * dt * Q = dt * Q ↔ c = 1 := by
  constructor
  · intro h
    have : (c - 1) * (dt * Q) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h1 | h1
    · grind
    · rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> grind
  · intro h; subst h; grind

/-! ## The zero-volume clamp -/

/-- adjust.f90 172-177 on one element, after `VolumeArtificialInflow = 0` (runge_kutta2.f90 72):
returns (new volume, artificial inflow). -/
def clamp (vzero V : Rat) : Rat × Rat :=
  if V < vzero then (vzero, vzero - V) else (V, 0)

theorem clamp_books_exactly (vzero V : Rat) :
    (clamp vzero V).1 = V + (clamp vzero V).2 ∧ 0 ≤ (clamp vzero V).2 ∧ vzero ≤ (clamp vzero V).1 := by
  unfold clamp; split <;> grind

/-! ## The budget -/

def sumE (f : Elem → Rat) : List Elem → Rat
  | [] => 0
  | e :: es => f e + sumE f es

def toPairs (E : List Elem) : List (List Nat × List Nat) := E.map fun e => (e.ins, e.outs)

theorem sumE_split (dt : Rat) (q : Nat → Rat) (E : List Elem) :
    sumE (elemV1 dt q) E
      = sumE (·.V0) E + dt * (totalNet q (toPairs E) + sumE (·.lat) E + sumE (·.ov) E) + sumE (·.ai) E := by
  induction E with
  | nil => simp [sumE, totalNet, toPairs, lsum]; grind
  | cons e es ih =>
    simp only [sumE] at ih ⊢
    have : totalNet q (toPairs (e :: es)) = elemNet q (e.ins, e.outs) + totalNet q (toPairs es) := by
      simp [totalNet, toPairs, lsum]
    rw [this, ih]; unfold elemV1; grind

/-- **Step budget.** Any network of CC and JM elements whose faces all lie in the face list `F`. -/
theorem step_budget (dt : Rat) (q : Nat → Rat) (F : List Nat) (hnd : F.Nodup) (E : List Elem)
    (hsub : ∀ e ∈ E, ∀ f ∈ e.ins ++ e.outs, f ∈ F) :
    sumE (elemV1 dt q) E
      = sumE (·.V0) E
        + dt * (lsum (F.map fun f => q f * ((inCount f (toPairs E) : Rat) - (outCount f (toPairs E) : Rat)))
                + sumE (·.lat) E + sumE (·.ov) E)
        + sumE (·.ai) E := by
  rw [sumE_split, network_netQ q F hnd (toPairs E)]
  intro p hp
  simp only [toPairs, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  exact hsub e he

/-- Worked network: an inflow conduit (face 0 → 1), a junction fed by it and by a second
conduit (face 5 → 2), draining into an outlet conduit (3 → 4). Lateral 0.1 on the junction,
no overflow, 0.01 m³ of artificial inflow in the outlet conduit. -/
example (dt : Rat) (q : Nat → Rat) (V : Nat → Rat) :
    sumE (elemV1 dt q)
      [⟨[0], [1], V 0, 0, 0, 0⟩, ⟨[5], [2], V 1, 0, 0, 0⟩,
       ⟨[1, 2], [3], V 2, 1/10, 0, 0⟩, ⟨[3], [4], V 3, 0, 0, 1/100⟩]
    = V 0 + V 1 + V 2 + V 3 + dt * (q 0 + q 5 - q 4 + 1/10) + 1/100 := by
  simp [sumE, elemV1, elemNet, flowSum, lsum]; grind

end Swmm5Plus
