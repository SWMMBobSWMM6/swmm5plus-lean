import Swmm5Plus.Defs
/-!
# The V-shape (checkerboard) filters

`adjust_Vfilter` (adjust.f90 256-325) runs every RK stage. The flowrate filter is ON by default
(`Adjust%Flowrate%ApplyYN = .true.`, `Coef = 1.0`, define_settings.f90 45-47). The head filter is
OFF (`Adjust%Head%ApplyYN = .false.`, with the comment "BUG IN CODE FOR ADJUSTMENT").

`adjust_Vshaped_flowrate` (adjust.f90 1090-1200) acts only where the element flow is a strict
local extremum of its two face flows (the product of the two `util_sign_with_ones_or_zero` values
is positive) and the depth is above `SmallDepthMultiplier·MomentumDepthCutoff`:
```fortran
elemFlow(thisP)  =  (oneR - Vcoef(thisP)) * elemFlow(thisP) &
        + Vcoef(thisP) * onehalfR * (faceflow(mapDn(thisP)) + faceflow(mapUp(thisP)))
```
* `vfilter_contracts`: the distance to the face average is multiplied by `1 − Coef`. With the
  default `Coef = 1` the spike is removed outright (the element takes the face average).
* `vfilter_bounded`: for `0 ≤ Coef ≤ 1` the new flow stays between the old flow and the face average.
* `vfilter_amplifies`: `Coef` is read from the settings file with no range check
  (define_settings.f90 1009). For `Coef > 2` the filter flips the spike to the other side AND makes
  it larger, the opposite of what it is for.
* It changes element flow (momentum), never a face flux or a volume, so none of the conservation
  theorems are affected.

`adjust_Vshaped_head_CC` (adjust.f90 1206-1290) has the same form on surcharged heads
(`vhead_contracts`), but it is off by default, which also keeps the Preissmann slot routine that
follows it (`slot_Vshaped_adjust`, preissmann_slot.f90 745-751) out of a default run.
-/
namespace Swmm5Plus

def vblend (c Q avg : Rat) : Rat := (1 - c) * Q + c * avg

theorem vfilter_contracts (c Q fu fd : Rat) :
    vblend c Q ((1/2) * (fd + fu)) - (1/2) * (fd + fu) = (1 - c) * (Q - (1/2) * (fd + fu)) := by
  unfold vblend; grind

theorem vfilter_default_removes (Q fu fd : Rat) : vblend 1 Q ((1/2) * (fd + fu)) = (1/2) * (fd + fu) := by
  unfold vblend; grind

theorem vfilter_bounded (c Q a : Rat) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (Q ≤ a → Q ≤ vblend c Q a ∧ vblend c Q a ≤ a) ∧
    (a ≤ Q → a ≤ vblend c Q a ∧ vblend c Q a ≤ Q) := by
  unfold vblend
  constructor
  · intro h
    have := Rat.mul_nonneg h0 (by grind : 0 ≤ a - Q)
    have := Rat.mul_nonneg (by grind : 0 ≤ 1 - c) (by grind : 0 ≤ a - Q)
    constructor <;> grind
  · intro h
    have := Rat.mul_nonneg h0 (by grind : 0 ≤ Q - a)
    have := Rat.mul_nonneg (by grind : 0 ≤ 1 - c) (by grind : 0 ≤ Q - a)
    constructor <;> grind

/-- `Coef = 3`: a spike of +1 above the average becomes a spike of −2 below it. -/
theorem vfilter_amplifies : vblend 3 1 0 = -2 := by unfold vblend; grind

theorem vfilter_amplifies_general (c Q a : Rat) (hc : 2 < c) :
    let d := Q - a
    let d' := vblend c Q a - a
    d' = (1 - c) * d ∧ 1 < c - 1 := by
  intro d d'
  constructor
  · show vblend c Q a - a = (1 - c) * (Q - a); unfold vblend; grind
  · grind

/-- adjust.f90, `adjust_Vshaped_head_CC`:
`eHead = (oneR - coef) * eHead + coef * onehalfR * (fHup(fDn) + fHdn(fUp))`. -/
theorem vhead_contracts (c H hu hd : Rat) :
    vblend c H ((1/2) * (hu + hd)) - (1/2) * (hu + hd) = (1 - c) * (H - (1/2) * (hu + hd)) := by
  unfold vblend; grind

end Swmm5Plus
