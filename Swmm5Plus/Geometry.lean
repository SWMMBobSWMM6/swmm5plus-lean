import Swmm5Plus.Defs
import Swmm5Plus.Interp
import Swmm5Plus.Momentum
/-!
# Cross-section geometry (`geometry_lowlevel.f90` and the shape files)

Every element's depth, area, top width, perimeter and hydraulic radius come from these
formulas on every step. For each shape this file checks the three things that must agree:
**area from depth**, **depth from volume** (its inverse), and **top width**, which must be the
rate at which area grows with depth. It also checks the **joins** between the pieces of the
composite closed shapes.

Real powers and roots are handled without axioms. A square root is a number `q ≥ 0` with
`q * q = x`, passed in as a hypothesis. `y^1.5` is written with `y = t²`, and `(x)^(2/3)` is a
`q ≥ 0` with `q³ = x²`.

**Open channels** (`rectangular_channel`, `trapezoidal_channel`, `triangular_channel`,
`parabolic_channel`):
* `*_roundtrip`: depth from volume undoes area from depth for every depth `≥ 0`.
* `*_dA_exact`: for the straight-sided shapes, top width is linear in depth, so
  `A(y₂) − A(y₁) = ½(T(y₁) + T(y₂))(y₂ − y₁)` exactly. Top width is the derivative of area.
* `*_side_length`: perimeter side terms are `y·√(1+s²)`, the true length of a side of slope `s`.
* `parabolic_dA_bounds`: for the parabola `T(y₁)Δy ≤ ΔA ≤ T(y₂)Δy`, the integral of the width.
* `above_full_consistent`: above full the channel continues as vertical walls of width `Bmax`.

**Closed composite shapes:**
* `rect_triang_*`: the triangular bottom and the rectangle meet with matching area and top width,
  and depth from volume undoes area in both pieces.
* `mod_basket_topwidth_join`: the arch's chord equals the rectangle's width at the join.
* **Finding:** `rect_round_topwidth_uses_ybot`. `llgeo_rect_round_topwidth_from_depth_singular` sets
  `rBot => elemSGR(indx,esgr_Rectangular_Round_Ybot)`, so the rounded bottom's top width uses the
  arc's DEPTH as its radius. `rect_round_topwidth_ok_iff_semicircle`: the result is right only for a
  semicircular bottom (`rBot = wMax/2`). `rect_round_example`: a 1 m wide section with a 0.625 m
  bottom radius gets half the true width at the top of the arc, and 58% of it at mid-arc.
* **Finding:** `perimeter_gap`. `llgeo_rect_round_perimeter_from_depth_singular` tests
  `depth < yBot`, then `depth > yBot`, so a depth of exactly `yBot` falls through to the full-pipe
  branch. `llgeo_rectangular_closed_perimeter_from_depth_singular` does the same at exactly
  `ZeroValue%Depth`, with `<` then `>`.
-/
namespace Swmm5Plus

theorem sq_inj_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) : a = b := by
  rcases Rat.le_total (a := a) (b := b) with hab | hab
  · by_cases e : a = b
    · exact e
    · have lt : a < b := by grind
      have : a * a < b * b := by
        have h1 : a * a ≤ a * b := Rat.mul_le_mul_of_nonneg_left hab ha
        have h2 : a * b < b * b := by
          have : 0 < b - a := by grind
          have := Rat.mul_pos this (by grind : 0 < b)
          grind
        grind
      grind
  · by_cases e : a = b
    · exact e
    · have lt : b < a := by grind
      have : b * b < a * a := by
        have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left hab hb
        have h2 : b * a < a * a := by
          have : 0 < a - b := by grind
          have := Rat.mul_pos this (by grind : 0 < a)
          grind
        grind
      grind

theorem cube_inj_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a * a = b * b * b) : a = b := by
  have key : ∀ x y : Rat, 0 ≤ x → x < y → x * x * x < y * y * y := by
    intro x y hx hxy
    have hy : 0 < y := by grind
    have h1 : x * x ≤ x * y := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hxy) hx
    have h2 : x * y < y * y := by
      have := Rat.mul_pos (by grind : 0 < y - x) hy; grind
    have hxx : x * x < y * y := by grind
    have hxx0 : 0 ≤ x * x := Rat.mul_nonneg hx hx
    have h3 : x * x * x ≤ x * x * y := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hxy) hxx0
    have h4 : x * x * y < y * y * y := by
      have := Rat.mul_pos (by grind : 0 < y * y - x * x) hy; grind
    grind
  rcases Rat.le_total (a := a) (b := b) with hab | hab
  · by_cases e : a = b
    · exact e
    · have := key a b ha (by grind); grind
  · by_cases e : a = b
    · exact e
    · have := key b a hb (by grind); grind

/-! ## Rectangular channel -/

/-- `llgeo_rectangular_area_from_depth_pure`, `_depth_from_volume_pure`, `_topwidth_`, `_perimeter_`. -/
def rectA (B y : Rat) : Rat := y * B
def rectYofV (B L V : Rat) : Rat := V / (L * B)
def rectT (B : Rat) : Rat := B
def rectP (B y : Rat) : Rat := 2 * y + B

theorem rect_roundtrip (B L y : Rat) (hB : B ≠ 0) (hL : L ≠ 0) :
    rectYofV B L (rectA B y * L) = y := by unfold rectYofV rectA; grind

theorem rect_dA_exact (B y1 y2 : Rat) :
    rectA B y2 - rectA B y1 = (1/2) * (rectT B + rectT B) * (y2 - y1) := by
  unfold rectA rectT; grind

/-! ## Trapezoidal channel -/

def trapA (b sL sR y : Rat) : Rat := (b + (1/2) * (sL + sR) * y) * y
def trapT (b sL sR y : Rat) : Rat := b + y * (sL + sR)

/-- `llgeo_trapezoidal_depth_from_volume_pure`, with `m = ½(sL+sR)` and `q` standing for
`sqrt((b/m)**2 + fourR*(V/L)/m)`: depth `= -onehalfR * (b/m - q)`. -/
def trapYofV (b m q : Rat) : Rat := -(1/2) * (b / m - q)

theorem trap_area_m (b sL sR y : Rat) : trapA b sL sR y = (b + ((1/2) * (sL + sR)) * y) * y := by
  unfold trapA; grind

theorem trap_roundtrip (b m L y q : Rat) (hb : 0 ≤ b) (hm : 0 < m) (hL : L ≠ 0) (hy : 0 ≤ y)
    (hq : 0 ≤ q)
    (hqq : q * q = (b / m) * (b / m) + 4 * (((b + m * y) * y) * L / L) / m) :
    trapYofV b m q = y := by
  unfold trapYofV
  have hm0 : m ≠ 0 := by grind
  have hr : b / m * m = b := by grind
  have hnn : 0 ≤ b / m + 2 * y := by have := div_nonneg' hb hm; grind
  have hroot : q = b / m + 2 * y := by
    apply sq_inj_nonneg hq hnn
    rw [hqq]
    generalize hrr : b / m = r at hr ⊢
    subst hr
    have : ((r * m + m * y) * y) * L / L = (r * m + m * y) * y := by grind
    rw [this]
    have : 4 * ((r * m + m * y) * y) / m = 4 * (r * y) + 4 * (y * y) := by grind
    rw [this]; grind
  rw [hroot]; grind

theorem trap_dA_exact (b sL sR y1 y2 : Rat) :
    trapA b sL sR y2 - trapA b sL sR y1 = (1/2) * (trapT b sL sR y1 + trapT b sL sR y2) * (y2 - y1) := by
  unfold trapA trapT; grind

/-- A side of slope `s` (horizontal per vertical) and height `y` has length `y·√(1+s²)`. -/
theorem side_length (s y q : Rat) (hq : q * q = 1 + s * s) :
    (y * q) * (y * q) = y * y + (s * y) * (s * y) := by grind

/-! ## Triangular channel -/

def triA (s y : Rat) : Rat := s * (y * y)
def triT (s y : Rat) : Rat := 2 * s * y

theorem tri_roundtrip (s L y q : Rat) (hs : 0 < s) (hL : 0 < L) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hqq : q * q = (triA s y * L) / (L * s)) : q = y := by
  apply sq_inj_nonneg hq hy
  rw [hqq]; unfold triA
  have : L * s ≠ 0 := by have := Rat.mul_pos hL hs; grind
  grind

theorem tri_dA_exact (s y1 y2 : Rat) :
    triA s y2 - triA s y1 = (1/2) * (triT s y1 + triT s y2) * (y2 - y1) := by
  unfold triA triT; grind

/-! ## Parabolic channel, with `y = t²` -/

/-- `(fourR/threeR) * r * depth * sqrt(depth)` at `depth = t²`. -/
def parA (r t : Rat) : Rat := (4/3) * r * (t * t) * t
/-- `twoR * r * sqrt(depth)`. -/
def parT (r t : Rat) : Rat := 2 * r * t

/-- `(threefourthR * (V/L) / r) ** twothirdR`: with `x = ¾A/r = t³`, the code's `q = x^(2/3)` is the
non-negative `q` with `q³ = x²`; it equals the depth `t²`. -/
theorem par_roundtrip (r t q : Rat) (hr : 0 < r) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hqq : q * q * q = ((3/4) * parA r t / r) * ((3/4) * parA r t / r)) : q = t * t := by
  apply cube_inj_nonneg hq (Rat.mul_nonneg ht ht)
  rw [hqq]; unfold parA
  have : r ≠ 0 := by grind
  grind

/-- Area grows at least at the starting width and at most at the final width. -/
theorem par_dA_bounds (r t1 t2 : Rat) (hr : 0 ≤ r) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    parT r t1 * (t2 * t2 - t1 * t1) ≤ parA r t2 - parA r t1 ∧
    parA r t2 - parA r t1 ≤ parT r t2 * (t2 * t2 - t1 * t1) := by
  unfold parT parA
  have d : 0 ≤ t2 - t1 := by grind
  -- ΔA − T1·Δy = (2r/3)(t2−t1)²(2t2+t1) ≥ 0 and T2·Δy − ΔA = (2r/3)(t2−t1)²(t2+2t1) ≥ 0
  have e1 : (4/3) * r * (t2 * t2) * t2 - (4/3) * r * (t1 * t1) * t1 - 2 * r * t1 * (t2 * t2 - t1 * t1)
          = (2/3) * r * ((t2 - t1) * (t2 - t1)) * (2 * t2 + t1) := by grind
  have e2 : 2 * r * t2 * (t2 * t2 - t1 * t1) - ((4/3) * r * (t2 * t2) * t2 - (4/3) * r * (t1 * t1) * t1)
          = (2/3) * r * ((t2 - t1) * (t2 - t1)) * (t2 + 2 * t1) := by grind
  have p1 : 0 ≤ (2/3) * r * ((t2 - t1) * (t2 - t1)) * (2 * t2 + t1) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hr) (Rat.mul_nonneg d d)) (by grind)
  have p2 : 0 ≤ (2/3) * r * ((t2 - t1) * (t2 - t1)) * (t2 + 2 * t1) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hr) (Rat.mul_nonneg d d)) (by grind)
  constructor <;> grind

/-! ## Open channels above full (`llgeo_openchannel_*_above_full_pure`) -/

theorem above_full_consistent (Df Vf Pf L Bm V : Rat) (hL : L ≠ 0) (hB : Bm ≠ 0) :
    let y := Df + (V - Vf) / (L * Bm)
    let P := Pf + 2 * (V - Vf) / (L * Bm)
    Vf + (y - Df) * Bm * L = V ∧ P = Pf + 2 * (y - Df) := by
  intro y P; constructor <;> (simp only [y, P]; grind)

/-! ## Rectangular-triangular closed conduit -/

/-- ic_lowlevel.f90: `BottomSlope = BreadthMax / (2 * BottomDepth)`,
`BottomArea = onehalf * BottomDepth * BreadthMax`. -/
def rtSlope (B bd : Rat) : Rat := B / (2 * bd)
def rtBotArea (B bd : Rat) : Rat := (1/2) * bd * B

theorem rect_triang_area_join (B bd : Rat) (hbd : bd ≠ 0) :
    bd * bd * rtSlope B bd = rtBotArea B bd := by unfold rtSlope rtBotArea; grind

theorem rect_triang_topwidth_join (B bd : Rat) (hbd : bd ≠ 0) :
    2 * rtSlope B bd * bd = B := by unfold rtSlope; grind

/-- Rectangular piece of `rectangular_triangular_depth_from_volume`, `breadth = FullTopWidth = BreadthMax`. -/
theorem rect_triang_roundtrip_upper (B bd L y : Rat) (hB : B ≠ 0) (hL : L ≠ 0) :
    bd + ((rtBotArea B bd + (y - bd) * B) * L / L - rtBotArea B bd) / B = y := by grind

/-! ## Arches: modified basket top and rect-round bottom

An arch of radius `r` subtending angle `θ`: with `c = cos(θ/2)`, `s = sin(θ/2)`, `c² + s² = 1`,
the chord is `2 r s` and the arch height is `r (1 − c)` (ic_lowlevel.f90 and EPA xsect.c). -/

theorem chord_from_height (r c s q : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) (hcs : c * c + s * s = 1)
    (hq : 0 ≤ q) (hqq : q * q = (r * (1 - c)) * (2 * r - r * (1 - c))) :
    2 * q = 2 * r * s := by
  have : q = r * s := sq_inj_nonneg hq (Rat.mul_nonneg hr hs) (by rw [hqq]; grind)
  grind

/-- `llgeo_mod_basket_topwidth_from_depth_singular` at the join (`emptyDepth` = arch height):
`twoR * sqrt(emptyDepth * (twoR * rTop - emptyDepth))` equals `BreadthMax = 2 rTop sin(θ/2)`. -/
theorem mod_basket_topwidth_join (r c s q : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) (hcs : c * c + s * s = 1)
    (hq : 0 ≤ q) (hqq : q * q = (r * (1 - c)) * (2 * r - r * (1 - c))) :
    2 * q = 2 * r * s := chord_from_height r c s q hr hs hcs hq hqq

/-- The rect-round top width as coded, at depth `y` in the bottom arch: the radius slot holds
`yBot = r(1 − c)`. Squared, to stay rational. -/
def rrTopwidthSqCoded (yBot y : Rat) : Rat := 4 * (y * (2 * yBot - y))
def rrTopwidthSqTrue (r y : Rat) : Rat := 4 * (y * (2 * r - y))

theorem rect_round_topwidth_uses_ybot (r c y : Rat) :
    rrTopwidthSqCoded (r * (1 - c)) y = rrTopwidthSqTrue (r * (1 - c)) y := rfl

/-- At the top of the arch (`y = yBot`) the coded width equals the true width `wMax = 2 r s` only
for a semicircle (`c = 0`, `s = 1`). -/
theorem rect_round_topwidth_ok_iff_semicircle (r c s : Rat) (hr : 0 < r) (hs : 0 < s)
    (hc : 0 ≤ c) (hcs : c * c + s * s = 1) :
    rrTopwidthSqCoded (r * (1 - c)) (r * (1 - c)) = (2 * r * s) * (2 * r * s) ↔ c = 0 := by
  unfold rrTopwidthSqCoded
  constructor
  · intro h
    -- 4 r²(1−c)² = 4 r² s² = 4 r² (1 − c²)  ⇒  (1−c)² = (1−c)(1+c)  ⇒  (1−c)·2c = 0
    have hr2 : r * r ≠ 0 := by have := Rat.mul_pos hr hr; grind
    have e : (1 - c) * (1 - c) = (1 - c) * (1 + c) := by
      have : 4 * (r * r) * ((1 - c) * (1 - c)) = 4 * (r * r) * ((1 - c) * (1 + c)) := by grind
      have h4 : 4 * (r * r) ≠ 0 := by grind
      grind
    have : (1 - c) * (2 * c) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h1 | h1
    · -- c = 1 forces s = 0
      have : s * s = 0 := by grind
      have := Rat.mul_pos hs hs; grind
    · grind
  · intro h; subst h
    have : s * s = 1 := by grind
    grind

/-- Worked case: `wMax = 1 m`, `rBot = 0.625 m` (a 3-4-5 arch: `s = 4/5`, `c = 3/5`), so `yBot = 0.25 m`.
At the top of the arch the coded width² is 0.25 against the true 1 (width 0.5 m against 1 m).
At mid-arch (`y = 0.125 m`) it is 3/16 against 9/16 (0.43 m against 0.75 m). -/
theorem rect_round_example :
    rrTopwidthSqCoded (1/4) (1/4) = 1/4 ∧ rrTopwidthSqTrue (5/8) (1/4) = 1 ∧
    rrTopwidthSqCoded (1/4) (1/8) = 3/16 ∧ rrTopwidthSqTrue (5/8) (1/8) = 9/16 := by
  unfold rrTopwidthSqCoded rrTopwidthSqTrue; decide +kernel

/-! ## The perimeter gaps -/

/-- `llgeo_rect_round_perimeter_from_depth_singular`'s branch tests, as coded. Returns which branch
runs: 0 zero, 1 arch, 2 rectangle, 3 full. -/
def rrPerimeterBranch (zeroDepth yBot fullDepth y : Rat) : Nat :=
  if y ≤ zeroDepth then 0
  else if y > zeroDepth ∧ y < yBot then 1
  else if y > yBot ∧ y < fullDepth then 2
  else 3

def rcPerimeterBranch (zeroDepth fullDepth y : Rat) : Nat :=
  if y < zeroDepth then 0
  else if y > zeroDepth ∧ y < fullDepth then 1
  else 2

theorem perimeter_gap (zeroDepth yBot fullDepth : Rat) (h0 : zeroDepth < yBot) :
    rrPerimeterBranch zeroDepth yBot fullDepth yBot = 3 ∧
    rcPerimeterBranch zeroDepth fullDepth zeroDepth = 2 := by
  unfold rrPerimeterBranch rcPerimeterBranch
  constructor
  · rw [if_neg (by grind), if_neg (by grind), if_neg (by grind)]
  · rw [if_neg (by grind), if_neg (by grind)]

/-! ## Filled circular (`filled_circular_conduit.f90`, `ic_lowlevel.f90`)

**Finding:** `filled_sediment_perimeter`. At start-up the sediment's wetted perimeter is
`bottomArea / bottomHydRadius` with
`bottomHydRadius = llgeo_tabular_from_depth_singular(mm, SedimentDepth, fullHydRadius(mm), …, RCirc)`.
`fullHydRadius` is `er_FullHydRadius`, which holds EPA's `rFull` for the *flow* section left above the
sediment, not the whole pipe's `D/4` that `RCirc` is normalised by. The flow perimeter is then
`P_total − P_sed·(D/4)/rF + T_sed` instead of `P_total − P_sed + T_sed`. -/

/-- The flow-section perimeter as coded, given the true sediment arc `pSed`, the hydraulic radius
used `rF` and the whole-pipe value `r4 = D/4`. -/
def filledPerimCode (pTot pSed tSed rF r4 : Rat) : Rat := pTot - pSed * (r4 / rF) + tSed
def filledPerimTrue (pTot pSed tSed : Rat) : Rat := pTot - pSed + tSed

theorem filled_sediment_perimeter (pTot pSed tSed rF r4 : Rat) (hrF : 0 < rF) (hp : 0 < pSed) :
    filledPerimCode pTot pSed tSed rF r4 = filledPerimTrue pTot pSed tSed ↔ rF = r4 := by
  unfold filledPerimCode filledPerimTrue
  have hrF0 : rF ≠ 0 := by grind
  constructor
  · intro h
    have e : pSed * (r4 / rF) = pSed := by grind
    have e2 : r4 / rF = 1 := by
      have : pSed * (r4 / rF - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h1 | h1
      · grind
      · grind
    have : r4 = rF := by
      have := congrArg (· * rF) e2; simp only at this
      rw [Rat.div_mul_cancel hrF0] at this; grind
    grind
  · intro h; subst h
    have : rF / rF = 1 := by grind
    rw [this]; grind

/-- At zero water depth (`pTot = pSed`) the coded flow perimeter is negative once
`pSed·(r4/rF − 1) > tSed`. Engine values for a 1 m pipe with 0.8 m of sediment: `rF = 0.0719 m`
(the link's `FullHydRadius`), sediment arc 2.2143 m, sediment top 0.8 m. -/
theorem filled_perimeter_negative_example :
    filledPerimCode (22143/10000) (22143/10000) (4/5) (719/10000) (1/4) < 0 ∧
    filledPerimTrue (22143/10000) (22143/10000) (4/5) = 4/5 := by
  unfold filledPerimCode filledPerimTrue; constructor <;> decide +kernel

/-- **Finding:** `filled_topwidth_scale`. When the sediment is above the midpoint, `ic_lowlevel.f90`
resets `er_BreadthMax` to the sediment's top width `Bsed`, but `filled_circular_topwidth_from_depth`
still forms `TCirc(y/D) * breadthMax`, and `TCirc` is normalised by the diameter `D`.
`Bsed = 2√(s(D−s))` and `D² − Bsed² = (D − 2s)²`, so `Bsed < D` for every sediment depth except
exactly `D/2`: the top width is scaled down by `Bsed/D` (0.8 for `s = 0.8 D`). -/
theorem filled_topwidth_scale (D s q : Rat) (hq : q * q = s * (D - s)) :
    D * D - (2 * q) * (2 * q) = (D - 2 * s) * (D - 2 * s) := by grind

theorem filled_topwidth_example : (2 * (2/5 : Rat)) * (2 * (2/5)) = 4 * ((4/5) * (1 - 4/5)) := by
  decide +kernel

end Swmm5Plus
