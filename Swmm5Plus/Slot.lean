import Swmm5Plus.Defs
/-!
# Preissmann slot: the width is chosen so the slot wave travels at the target celerity

* Static slot: `T = g·Afull/c²` makes the slot gravity-wave speed `√(g·Afull/T)` exactly `c`
  (`static_celerity`), and slot depth × width × length gives back the surcharge volume, so the
  head the slot reports carries exactly the stored water (`static_volume_roundtrip`).
* `PCelerity = min(Target/P, Target)` equals `Target/P` and never exceeds the target whenever
  `P ≥ 1`, which the dynamic slot guarantees with `max(…, 1)` (`pCelerity_of_ge_one`, `pNumber_ge_one`).
* **Finding.** The default dynamic slot (preissmann_slot.f90 605-607) computes the width as
  `dSlotArea / dSlotDepth` where `dSlotDepth = dSlotArea·c²/(g·Afull)`. Whenever
  `dSlotArea ≠ 0` this is identically `g·Afull/c²`, the static width (`dynamic_width_eq_static`).
  When the slot volume does not change over a step, `dSlotArea = 0` and the denominator is
  exactly zero (`dynamic_width_zero_denominator`): Fortran evaluates `0/0`, which is IEEE NaN.
  Computing `g·Afull/c²` directly gives the same width for every other input and no NaN.
-/
namespace Swmm5Plus

theorem static_celerity (g Af c : Rat) (hg : g ≠ 0) (hA : Af ≠ 0) (hc : c ≠ 0) :
    g * Af / slotWidthStatic g Af c = c * c := by
  unfold slotWidthStatic
  have : c * c ≠ 0 := by grind
  grind

theorem static_volume_roundtrip (g Af c V Vfull L : Rat)
    (hg : g ≠ 0) (hA : Af ≠ 0) (hc : c ≠ 0) (hL : L ≠ 0) (hV : Vfull ≤ V) :
    Vfull + (slotArea V Vfull L / slotWidthStatic g Af c) * slotWidthStatic g Af c * L = V := by
  have hT : slotWidthStatic g Af c ≠ 0 := by
    unfold slotWidthStatic
    have : c * c ≠ 0 := by grind
    grind
  unfold slotArea maxR
  rw [if_pos (by grind)]
  grind

theorem pCelerity_of_ge_one (cT P : Rat) (hc : 0 ≤ cT) (hP : 1 ≤ P) :
    pCelerity cT P = cT / P ∧ cT / P ≤ cT := by
  have hP0 : 0 < P := by grind
  have hle : cT / P ≤ cT := by
    -- cT/P · P = cT and P ≥ 1
    have e : cT / P * P = cT := by grind
    have hq : 0 ≤ cT / P := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr hP0))
    have : cT / P * 1 ≤ cT / P * P := Rat.mul_le_mul_of_nonneg_left hP hq
    grind
  unfold pCelerity minR
  exact ⟨by rw [if_pos hle], hle⟩

/-- preissmann_slot.f90 588: `PNumber = max(onehalf*(fPNumber(up) + fPNumber(dn)), oneR)`. -/
theorem pNumber_ge_one (pu pd : Rat) : 1 ≤ maxR ((1/2) * (pu + pd)) 1 := by
  unfold maxR; split <;> grind

/-- The default dynamic slot's width equals the static width whenever the slot area changed. -/
theorem dynamic_width_eq_static (dA c g Af : Rat)
    (hd : dA ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (hA : Af ≠ 0) :
    slotWidthDynamic dA c g Af = slotWidthStatic g Af c := by
  unfold slotWidthDynamic dSlotDepth slotWidthStatic
  have : c * c ≠ 0 := by grind
  have : g * Af ≠ 0 := by grind
  grind

/-- …and its denominator is zero exactly when the slot area did not change. In Fortran this
is `0.0/0.0` = NaN (Lean's `Rat` would silently give 0, so the statement is about the
denominator, not the quotient). -/
theorem dynamic_width_zero_denominator (dA c g Af : Rat) (hc : c ≠ 0) (hg : g ≠ 0) (hA : Af ≠ 0) :
    dSlotDepth dA c g Af = 0 ↔ dA = 0 := by
  unfold dSlotDepth
  have : c * c ≠ 0 := by grind
  have : g * Af ≠ 0 := by grind
  constructor
  · intro h; grind
  · intro h; subst h; grind

end Swmm5Plus
