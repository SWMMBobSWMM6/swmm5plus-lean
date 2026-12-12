import Swmm5Plus.Continuity
/-!
# Momentum: implicit friction can slow the flow but never reverse it

`ll_momentum_solve_CC` (rk2_lowlevel.f90 461-463) puts friction in the denominator:
`M = (V0·u0 + crk·dt·S) / (1 + crk·dt·γ)`. This file proves why that matters.

* Every friction coefficient SWMM5+ builds is `≥ 0`: Manning (both branches), Darcy-Weisbach,
  and the minor-loss term (`gammaCM_nonneg`, `gammaCMrev_nonneg`, `gammaDW_nonneg`,
  `gammaML_ge`). So the denominator is at least 1 and never zero (`momSolve_denom_ge_one`).
* With no driving source, friction alone moves the momentum toward zero but never past it,
  for ANY time step (`momSolve_friction_only_pos`, `_neg`). The explicit form
  `M0·(1 − crk·dt·γ)` reverses the flow once `crk·dt·γ > 1` (`explicit_reverses`).
* The coefficients are the textbook friction terms: `γ·Q` is `g·A·Sf` with Manning's
  `Sf = n²v|v|/R^{4/3}` (`gammaCM_is_manning`) and Darcy's `Sf = f v|v|/(8gR)` (`gammaDW_is_darcy`).
* Spreading a link's minor loss `K` evenly over its `N` elements (ic_lowlevel.f90 1435) gives the
  whole link exactly `K·v|v|/(2g)` of head loss, whatever the element lengths (`minorloss_split`).
-/
namespace Swmm5Plus

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by unfold absR; split <;> grind

theorem absR_mul_self (v : Rat) : v * absR v = absR v * v := by grind

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hx' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hx' hx'
    grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-! ## The friction coefficients are non-negative -/

theorem gammaCM_nonneg (g n v R43 : Rat) (hg : 0 ≤ g) (hR : 0 < R43) : 0 ≤ gammaCM g n v R43 := by
  unfold gammaCM
  exact div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg hg (sq_nonneg' n)) (absR_nonneg v)) hR

theorem gammaCMrev_nonneg (g n rf v vOld R43 : Rat) (hg : 0 ≤ g) (hR : 0 < R43) :
    0 ≤ gammaCMrev g n rf v vOld R43 := by
  unfold gammaCMrev
  have hs : 0 ≤ absR v + absR vOld := by have := absR_nonneg v; have := absR_nonneg vOld; grind
  exact div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hg (sq_nonneg' (rf * n)))
    (by grind)) hs) hR

theorem gammaDW_nonneg (f v Af Pf : Rat) (hf : 0 ≤ f) (hA : 0 < Af) (hP : 0 < Pf) :
    0 ≤ gammaDW f v Af Pf := by
  unfold gammaDW
  have : 0 < 8 * Af / Pf := by
    rw [Rat.div_def]; exact Rat.mul_pos (Rat.mul_pos (by grind) hA) (Rat.inv_pos.mpr hP)
  exact div_nonneg' (Rat.mul_nonneg hf (absR_nonneg v)) this

theorem gammaML_ge (gam0 v K L : Rat) (hK : 0 ≤ K) (hL : 0 < L) : gam0 ≤ gammaML gam0 v K L := by
  unfold gammaML
  have : 0 ≤ absR v * K / (2 * L) :=
    div_nonneg' (Rat.mul_nonneg (absR_nonneg v) hK) (Rat.mul_pos (by grind) hL)
  grind

/-! ## The implicit solve -/

theorem momSolve_denom_ge_one (crk dt gam : Rat) (hc : 0 ≤ crk) (hd : 0 ≤ dt) (hg : 0 ≤ gam) :
    1 ≤ 1 + crk * dt * gam := by
  have := Rat.mul_nonneg (Rat.mul_nonneg hc hd) hg
  grind

/-- Friction alone, positive flow: the new momentum is positive and no larger than before,
for every time step and every non-negative friction coefficient. -/
theorem momSolve_friction_only_pos (V0 u0 crk dt gam : Rat)
    (hc : 0 ≤ crk) (hd : 0 ≤ dt) (hg : 0 ≤ gam) (hM : 0 < V0 * u0) :
    0 < momSolve V0 u0 crk dt 0 gam ∧ momSolve V0 u0 crk dt 0 gam ≤ V0 * u0 := by
  unfold momSolve
  have hk := Rat.mul_nonneg (Rat.mul_nonneg hc hd) hg
  have hD : 0 < 1 + crk * dt * gam := by grind
  have e : (V0 * u0 + crk * dt * 0) / (1 + crk * dt * gam) = V0 * u0 / (1 + crk * dt * gam) := by
    grind
  rw [e]
  refine ⟨div_pos'' hM hD, ?_⟩
  -- M/D ≤ M  ⇔  M ≤ M·D, and M·D = M + M·k ≥ M
  have h1 : V0 * u0 / (1 + crk * dt * gam) * (1 + crk * dt * gam) = V0 * u0 := by grind
  have hq : 0 < V0 * u0 / (1 + crk * dt * gam) := div_pos'' hM hD
  have : 0 ≤ V0 * u0 / (1 + crk * dt * gam) * (crk * dt * gam) := Rat.mul_nonneg (Rat.le_of_lt hq) hk
  grind
where
  div_pos'' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
    rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- Friction alone, negative flow: same, mirrored. -/
theorem momSolve_friction_only_neg (V0 u0 crk dt gam : Rat)
    (hc : 0 ≤ crk) (hd : 0 ≤ dt) (hg : 0 ≤ gam) (hM : V0 * u0 < 0) :
    momSolve V0 u0 crk dt 0 gam < 0 ∧ V0 * u0 ≤ momSolve V0 u0 crk dt 0 gam := by
  have := momSolve_friction_only_pos (-V0) u0 crk dt gam hc hd hg (by grind)
  unfold momSolve at *
  have e1 : (-V0 * u0 + crk * dt * 0) / (1 + crk * dt * gam)
          = -((V0 * u0 + crk * dt * 0) / (1 + crk * dt * gam)) := by
    have : 1 + crk * dt * gam ≠ 0 := by
      have := Rat.mul_nonneg (Rat.mul_nonneg hc hd) hg; grind
    grind
  rw [e1] at this
  grind

/-- Zero flow stays zero under friction alone. -/
theorem momSolve_friction_only_zero (V0 u0 crk dt gam : Rat) (hM : V0 * u0 = 0) :
    momSolve V0 u0 crk dt 0 gam = 0 := by
  unfold momSolve; rw [hM]; grind

/-- The explicit alternative `M0·(1 − crk·dt·γ)` reverses a positive flow as soon as
`crk·dt·γ > 1`. This is the instability the semi-implicit form removes. -/
theorem explicit_reverses (M0 k : Rat) (hM : 0 < M0) (hk : 1 < k) : M0 * (1 - k) < 0 := by
  have : 0 < M0 * (k - 1) := Rat.mul_pos hM (by grind)
  grind

/-- A worked case: `crk·dt·γ = 3` (for example dt = 6 s, crk = 1/2, γ = 1 1/s). Explicit gives
`−2·M0`; SWMM5+ gives `M0/4`. -/
example (M0 : Rat) : M0 * (1 - 3) = -2 * M0 ∧ momSolve M0 1 (1/2) 6 0 1 = M0 / 4 := by
  unfold momSolve; constructor <;> grind

/-! ## The coefficients are the textbook friction terms -/

/-- `γ·(A·v)` is `g·A·n²·v|v| / R^{4/3}`, i.e. `g·A·Sf` with Manning's friction slope. -/
theorem gammaCM_is_manning (g n v R43 A : Rat) :
    gammaCM g n v R43 * (A * v) = g * A * ((n * n) * v * absR v / R43) := by
  unfold gammaCM; grind

/-- `γ·(A·v)` is `g·A·Sf` with Darcy-Weisbach `Sf = f·v|v| / (8·g·R)`, `R = Afull/Pfull`. -/
theorem gammaDW_is_darcy (f v Af Pf A g : Rat) (hg : g ≠ 0) (hA : Af ≠ 0) (hP : Pf ≠ 0) :
    gammaDW f v Af Pf * (A * v) = g * A * (f * v * absR v / (8 * g * (Af / Pf))) := by
  unfold gammaDW; grind

/-! ## Minor losses spread over the elements of a link -/

theorem sumN_const (c : Rat) (N : Nat) : sumN (fun _ => c) N = (N : Rat) * c := by
  induction N with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN]; rw [ih]; push_cast; grind

/-- Head loss of one element from the minor-loss part of γ: the friction force
`γ_ML·Q = γ_ML·A·v` over the element length `L`, divided by `g·A`. -/
def elemMinorHeadLoss (K L v g : Rat) : Rat := (absR v * K / (2 * L)) * v * L / g

/-- ic_lowlevel.f90 1435 gives every element `K/N`. Summed over the link, the head loss is
exactly the minor-loss formula `K·v|v|/(2g)`, independent of how long each element is. -/
theorem minorloss_split (K v g : Rat) (L : Nat → Rat) (N : Nat) (hN : 0 < N)
    (hL : ∀ i, L i ≠ 0) (hg : g ≠ 0) :
    sumN (fun i => elemMinorHeadLoss (K / N) (L i) v g) N = K * v * absR v / (2 * g) := by
  have e : (fun i => elemMinorHeadLoss (K / N) (L i) v g)
         = (fun _ => (K / N) * v * absR v / (2 * g)) := by
    funext i; unfold elemMinorHeadLoss; have := hL i; grind
  rw [e, sumN_const]
  have : (N : Rat) ≠ 0 := by
    have : (0 : Rat) < N := by exact_mod_cast hN
    grind
  grind

end Swmm5Plus
