import Swmm5Plus.Defs
/-!
# Face interpolation: no new extremes, never a zero denominator, upwind when supercritical

SWMM5+ keeps its unknowns on elements and builds every face value (flow, area, depth, head)
by `faceInterp` from the two neighbouring elements. Three things have to hold for that to be
safe, and all three are proved here for every rational input:

1. **Bounded.** With positive weights the face value lies between the two element values
   (`faceInterp_between`). Interpolation never invents a flow or a depth outside its neighbours.
2. **Defined.** Whatever the velocity, wave speed and length, the limiter in
   `update_interpweights_CC` returns a weight in `[Minimum, Maximum]` (`wUQ_mem`, `wDQ_mem`),
   so the denominator is at least `2·Minimum > 0` (`faceInterp_denom_pos`).
3. **Physical.** Subcritical: each weight is the travel time of a characteristic across half the
   element (`wUQ_subcritical`, `wDQ_subcritical`). Supercritical: the downstream element's upstream
   weight jumps to `Maximum` (`wUQ_supercritical`), and the face value is pulled to within
   `wA/(Maximum + wA)` of the upstream element (`face_upwind_supercritical`).
-/
namespace Swmm5Plus

theorem div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem frac_le_one {wB wA : Rat} (hB : 0 < wB) (hA : 0 < wA) : wA / (wB + wA) ≤ 1 := by
  have hs : 0 < wB + wA := by grind
  have e : wA / (wB + wA) + wB / (wB + wA) = 1 := by grind
  have := div_pos' hB hs
  grind

theorem faceInterp_convex (vUp vDn wB wA : Rat) (h : wB + wA ≠ 0) :
    faceInterp vUp vDn wB wA = vUp + (vDn - vUp) * (wA / (wB + wA)) := by
  unfold faceInterp; grind

theorem faceInterp_const (v wB wA : Rat) (h : wB + wA ≠ 0) :
    faceInterp v v wB wA = v := by
  unfold faceInterp; grind

theorem faceInterp_symm (vUp vDn wB wA : Rat) :
    faceInterp vUp vDn wB wA = faceInterp vDn vUp wA wB := by
  unfold faceInterp; grind

/-- The face value lies between the two element values (either order). -/
theorem faceInterp_between (vUp vDn wB wA : Rat) (hB : 0 < wB) (hA : 0 < wA) :
    (vUp ≤ vDn → vUp ≤ faceInterp vUp vDn wB wA ∧ faceInterp vUp vDn wB wA ≤ vDn) ∧
    (vDn ≤ vUp → vDn ≤ faceInterp vUp vDn wB wA ∧ faceInterp vUp vDn wB wA ≤ vUp) := by
  have hs : 0 < wB + wA := by grind
  have hq : 0 ≤ wA / (wB + wA) := Rat.le_of_lt (div_pos' hA hs)
  have hq1 : wA / (wB + wA) ≤ 1 := frac_le_one hB hA
  rw [faceInterp_convex vUp vDn wB wA (by grind)]
  constructor
  · intro h
    have h0 : 0 ≤ vDn - vUp := by grind
    have a := Rat.mul_nonneg h0 hq
    have b : (vDn - vUp) * (wA / (wB + wA)) ≤ (vDn - vUp) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hq1 h0
    grind
  · intro h
    have h0 : 0 ≤ vUp - vDn := by grind
    have a := Rat.mul_nonneg h0 hq
    have b : (vUp - vDn) * (wA / (wB + wA)) ≤ (vUp - vDn) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hq1 h0
    grind

/-- Raising an element value never lowers the face value. -/
theorem faceInterp_mono_up (a b vDn wB wA : Rat) (hB : 0 < wB) (hA : 0 < wA) (h : a ≤ b) :
    faceInterp a vDn wB wA ≤ faceInterp b vDn wB wA := by
  have hs : 0 < wB + wA := by grind
  rw [faceInterp_convex a vDn wB wA (by grind), faceInterp_convex b vDn wB wA (by grind)]
  have hq1 : wA / (wB + wA) ≤ 1 := frac_le_one hB hA
  have h0 : 0 ≤ b - a := by grind
  have : (b - a) * (wA / (wB + wA)) ≤ (b - a) * 1 := Rat.mul_le_mul_of_nonneg_left hq1 h0
  grind

/-! ## The limiter always lands in `[Minimum, Maximum]` -/

theorem limitW_mem (wMin wMax w : Rat) (h : wMin ≤ wMax) :
    wMin ≤ limitW wMin wMax w ∧ limitW wMin wMax w ≤ wMax := by
  unfold limitW; dsimp only
  repeat' split
  all_goals grind

/-- A weight that already sits in `[Minimum, Maximum]` passes through unchanged. -/
theorem limitW_id (wMin wMax w : Rat) (h0 : 0 ≤ wMin) (h1 : wMin ≤ w) (h2 : w ≤ wMax) :
    limitW wMin wMax w = w := by
  unfold limitW; dsimp only
  repeat' split
  all_goals grind

theorem wUQ_mem (eps wMin wMax L v c : Rat) (h : wMin ≤ wMax) :
    wMin ≤ wUQ eps wMin wMax L v c ∧ wUQ eps wMin wMax L v c ≤ wMax :=
  limitW_mem wMin wMax _ h

theorem wDQ_mem (eps wMin wMax L v c : Rat) (h : wMin ≤ wMax) :
    wMin ≤ wDQ eps wMin wMax L v c ∧ wDQ eps wMin wMax L v c ≤ wMax :=
  limitW_mem wMin wMax _ h

/-- `face.f90` 1502 never divides by zero for flowrate, for ANY element state:
the denominator is at least `2·Minimum`. -/
theorem faceInterp_denom_pos (eps wMin wMax : Rat) (L1 v1 c1 L2 v2 c2 : Rat)
    (h0 : 0 < wMin) (h : wMin ≤ wMax) :
    2 * wMin ≤ wUQ eps wMin wMax L2 v2 c2 + wDQ eps wMin wMax L1 v1 c1 ∧
    0 < wUQ eps wMin wMax L2 v2 c2 + wDQ eps wMin wMax L1 v1 c1 := by
  have a := wUQ_mem eps wMin wMax L2 v2 c2 h
  have b := wDQ_mem eps wMin wMax L1 v1 c1 h
  grind

/-! ## What the weights mean -/

theorem absR_gt_of_lt_neg (x eps : Rat) (h : x < -eps) : absR x > eps := by
  unfold absR; split <;> grind

theorem absR_gt_of_gt (x eps : Rat) (h : eps < x) (he : 0 ≤ eps) : absR x > eps := by
  unfold absR; split <;> grind

/-- Subcritical (`0 ≤ v`, `v + eps < c`): the upstream weight is the time for the upstream-running
characteristic (speed `c - v`) to cross half the element, `(L/2)/(c - v)`, unless the limiter
clips it. -/
theorem wUQ_subcritical (eps wMin wMax L v c : Rat) (he : 0 ≤ eps) (hv : v - c < -eps)
    (h1 : wMin ≤ (1/2) * L / (c - v)) (h2 : (1/2) * L / (c - v) ≤ wMax) (h0 : 0 ≤ wMin) :
    wUQ eps wMin wMax L v c = (1/2) * L / (c - v) := by
  unfold wUQ invSpeedDif
  rw [if_pos (absR_gt_of_lt_neg _ _ hv)]
  have hne : v - c ≠ 0 := by grind
  have : -(1/2) * L * (1 / (v - c)) = (1/2) * L / (c - v) := by grind
  rw [this]; exact limitW_id _ _ _ h0 h1 h2

/-- Subcritical, downstream weight: `(L/2)/(c + v)`, the downstream characteristic's crossing time. -/
theorem wDQ_subcritical (eps wMin wMax L v c : Rat) (he : 0 ≤ eps) (hv : eps < v + c)
    (h1 : wMin ≤ (1/2) * L / (v + c)) (h2 : (1/2) * L / (v + c) ≤ wMax) (h0 : 0 ≤ wMin) :
    wDQ eps wMin wMax L v c = (1/2) * L / (v + c) := by
  unfold wDQ invSpeedSum
  rw [if_pos (absR_gt_of_gt _ _ hv he)]
  have : (1/2) * L * (1 / (v + c)) = (1/2) * L / (v + c) := by grind
  rw [this]; exact limitW_id _ _ _ h0 h1 h2

/-- Supercritical downstream flow (`v - c > eps`, `L > 0`): the raw time scale is negative
(no characteristic runs upstream) and the limiter sends it to `Maximum`. -/
theorem wUQ_supercritical (eps wMin wMax L v c : Rat) (he : 0 ≤ eps) (hv : eps < v - c)
    (hL : 0 < L) (h : wMin ≤ wMax) :
    wUQ eps wMin wMax L v c = wMax := by
  unfold wUQ invSpeedDif limitW
  rw [if_pos (absR_gt_of_gt _ _ hv he)]
  have hp : 0 < v - c := by grind
  have : 0 < (1/2) * L * (1 / (v - c)) :=
    Rat.mul_pos (Rat.mul_pos (by grind) hL) (div_pos' (by grind) hp)
  have hneg : -(1/2) * L * (1 / (v - c)) < 0 := by grind
  dsimp only
  rw [if_pos hneg]
  have : ¬ wMax < wMin := by grind
  rw [if_neg this]
  have : ¬ wMax > wMax := by grind
  rw [if_neg this]

/-- Near-critical (`|v - c| ≤ eps`, `L > 0`): the fallback in update.f90 571 is built so that
the weight comes out exactly `Maximum`. -/
theorem wUQ_nearcritical (eps wMin wMax L v c : Rat) (hv : ¬ absR (v - c) > eps)
    (hL : 0 < L) (h : wMin ≤ wMax) (h0 : 0 ≤ wMin) :
    wUQ eps wMin wMax L v c = wMax := by
  unfold wUQ invSpeedDif
  rw [if_neg hv]
  have : -(1/2) * L * (-wMax / ((1/2) * L)) = wMax := by
    have : (1/2) * L ≠ 0 := by grind
    grind
  rw [this]; exact limitW_id _ _ _ h0 h (Rat.le_refl)

/-- **Upwinding.** If the downstream element `B` is supercritical its upstream weight is
`Maximum`, and the face value sits within the fraction `wA/(Maximum + wA)` of the jump
`vDn - vUp`, measured from the upstream element value. With the default `Maximum = 1e8` and
any time scale `wA` of a few seconds this fraction is below `1e-7`. -/
theorem face_upwind_supercritical (eps wMin wMax : Rat) (LB vB cB : Rat) (vUp vDn wA : Rat)
    (he : 0 ≤ eps) (hv : eps < vB - cB) (hL : 0 < LB) (h : wMin ≤ wMax) (h0 : 0 < wMin)
    (hA : 0 < wA) :
    faceInterp vUp vDn (wUQ eps wMin wMax LB vB cB) wA
      = vUp + (vDn - vUp) * (wA / (wMax + wA)) := by
  rw [wUQ_supercritical eps wMin wMax LB vB cB he hv hL h]
  exact faceInterp_convex _ _ _ _ (by grind)

/-- The default limiter values in define_settings.f90 168-169 satisfy the hypotheses. -/
theorem default_limits : (0 : Rat) < 1/100000000 ∧ (1/100000000 : Rat) ≤ 100000000 := by
  constructor <;> grind

end Swmm5Plus
