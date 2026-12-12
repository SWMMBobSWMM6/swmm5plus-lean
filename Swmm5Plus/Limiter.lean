import Swmm5Plus.Continuity
/-!
# The face flowrate limiter: why `LocalVolumeFactor = 0.49` and not 1

`face_flowrate_limits_interior` (face.f90 1938-1939, 1965-1971) caps each face flow by what the
element on the giving side holds:
```fortran
faceR(thisF,fr_FlowrateMaxDownstream) = LocalVolumeFactor * (eFlowLat(eup(thisF)) + eVolume(eup(thisF)) / dt)
faceR(thisF,fr_FlowrateMaxUpstream)   = LocalVolumeFactor * (eFlowLat(edn(thisF)) + eVolume(edn(thisF)) / dt)
...
where (fFlow(thisF) > faceR(thisF,fr_FlowrateMaxDownstream))
    fFlow(thisF) = faceR(thisF,fr_FlowrateMaxDownstream)
endwhere
where (fFlow(thisF) < - faceR(thisF,fr_FlowrateMaxUpstream))
    fFLow(thisF) = -faceR(thisF,fr_FlowrateMaxUpstream)
endwhere
```
`eVolume` is `er_Volume_N0` ("must use N0 to ensure no negative volumes").

The cap is per FACE, but an element has two faces and can drain through both at once (flow
diverging from a high point). Each face may take `LVF·(Qlat + V0/dt)`, so the element can lose
twice that. The theorems:

* `faceLimit_mem`: after the two `where` blocks the flow lies in `[-MaxUp, MaxDn]`.
* `limited_volume_nonneg`: if `LVF ≤ 1/2`, every element whose two faces both went through the
  limiter ends each RK stage with `V ≥ 0`, whatever the face flows were (`crk ≤ 1`, `Qlat ≥ 0`).
* `limited_volume_sharp`: for every `LVF > 1/2` there are limited flows that drive `V` negative.
* `default_LVF_ok`: the default `0.49` (define_settings.f90 185) is under `1/2`, with 2% margin.

Limiting a face flow changes one number that both neighbours read, so it cannot break the
conservation theorems of `Continuity.lean`, which hold for any face flows.

Not covered: faces next to junction branches and diagnostic elements, which the routine sets
to `abs(nullvalueR)` so that "the limiter does not apply" (face.f90 1951-1957). An element with
one such face is not protected on that side.
-/
namespace Swmm5Plus

/-- face.f90 1938: `LocalVolumeFactor * (eFlowLat + eVolume / dt)` -/
def maxOut (lvf qlat V0 dt : Rat) : Rat := lvf * (qlat + V0 / dt)

/-- face.f90 1965-1971, the two `where` blocks in order. -/
def faceLimit (maxDn maxUp q : Rat) : Rat :=
  let q1 := if q > maxDn then maxDn else q
  if q1 < -maxUp then -maxUp else q1

theorem faceLimit_mem (maxDn maxUp q : Rat) (hd : 0 ≤ maxDn) (hu : 0 ≤ maxUp) :
    -maxUp ≤ faceLimit maxDn maxUp q ∧ faceLimit maxDn maxUp q ≤ maxDn := by
  unfold faceLimit; dsimp only
  repeat' split
  all_goals grind

theorem faceLimit_id (maxDn maxUp q : Rat) (h1 : -maxUp ≤ q) (h2 : q ≤ maxDn) :
    faceLimit maxDn maxUp q = q := by
  unfold faceLimit; dsimp only
  repeat' split
  all_goals grind

theorem maxOut_nonneg (lvf qlat V0 dt : Rat) (hl : 0 ≤ lvf) (hq : 0 ≤ qlat) (hV : 0 ≤ V0)
    (hdt : 0 < dt) : 0 ≤ maxOut lvf qlat V0 dt := by
  unfold maxOut
  have : 0 ≤ V0 / dt := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hV (Rat.le_of_lt (Rat.inv_pos.mpr hdt))
  exact Rat.mul_nonneg hl (by grind)

/-- **No negative volume.** Element with volume `V0 ≥ 0`, lateral inflow `qlat ≥ 0`. Its
upstream face flow `qu` and downstream face flow `qd` are arbitrary, then limited: on the
upstream face the element is the downstream neighbour, so it caps reverse flow
(`MaxUpstream`); on the downstream face it caps forward flow (`MaxDownstream`). The other
caps come from the neighbours and are any non-negative numbers. -/
theorem limited_volume_nonneg (lvf crk dt V0 qlat qu qd capUp capDn : Rat)
    (hl0 : 0 ≤ lvf) (hl : lvf ≤ 1/2) (hc0 : 0 ≤ crk) (hc : crk ≤ 1) (hdt : 0 < dt)
    (hV : 0 ≤ V0) (hq : 0 ≤ qlat) (hcu : 0 ≤ capUp) (hcd : 0 ≤ capDn) :
    0 ≤ volStep crk dt V0
          (netQ (faceLimit capUp (maxOut lvf qlat V0 dt) qu)
                (faceLimit (maxOut lvf qlat V0 dt) capDn qd) qlat) := by
  have hm := maxOut_nonneg lvf qlat V0 dt hl0 hq hV hdt
  have a := faceLimit_mem capUp (maxOut lvf qlat V0 dt) qu hcu hm
  have b := faceLimit_mem (maxOut lvf qlat V0 dt) capDn qd hm hcd
  generalize faceLimit capUp (maxOut lvf qlat V0 dt) qu = fu at *
  generalize faceLimit (maxOut lvf qlat V0 dt) capDn qd = fd at *
  unfold volStep netQ
  unfold maxOut at *
  -- net ≥ qlat − 2·lvf·(qlat + V0/dt) ≥ −V0/dt
  have hVd : 0 ≤ V0 / dt := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hV (Rat.le_of_lt (Rat.inv_pos.mpr hdt))
  have k1 : 0 ≤ (1 - 2 * lvf) * qlat := Rat.mul_nonneg (by grind) hq
  have k2 : 0 ≤ (1 - 2 * lvf) * (V0 / dt) := Rat.mul_nonneg (by grind) hVd
  have hnet : -(V0 / dt) ≤ fu - fd + qlat := by grind
  -- crk·dt·net ≥ −crk·V0 ≥ −V0
  have hcd' : 0 ≤ crk * dt := Rat.mul_nonneg hc0 (Rat.le_of_lt hdt)
  have m : crk * dt * (-(V0 / dt)) ≤ crk * dt * (fu - fd + qlat) :=
    Rat.mul_le_mul_of_nonneg_left hnet hcd'
  have e : crk * dt * (-(V0 / dt)) = -(crk * V0) := by grind
  have k3 : crk * V0 ≤ 1 * V0 := by
    have := Rat.mul_le_mul_of_nonneg_left hc hV
    grind
  grind

/-- **Sharp.** For any `LVF > 1/2` (and `crk = 1`), an element of volume 1 with no lateral
inflow, draining at the full cap through both faces, ends negative. -/
theorem limited_volume_sharp (lvf : Rat) (hl : 1/2 < lvf) :
    volStep 1 1 1 (netQ (faceLimit 0 (maxOut lvf 0 1 1) (-lvf))
                        (faceLimit (maxOut lvf 0 1 1) 0 lvf) 0) < 0 := by
  have e : maxOut lvf 0 1 1 = lvf := by unfold maxOut; grind
  rw [e, faceLimit_id 0 lvf (-lvf) (by grind) (by grind),
      faceLimit_id lvf 0 lvf (by grind) (by grind)]
  unfold volStep netQ; grind

theorem default_LVF_ok : (0 : Rat) ≤ 49/100 ∧ (49/100 : Rat) ≤ 1/2 := by
  constructor <;> grind

end Swmm5Plus
