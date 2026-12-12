import Swmm5Plus.Defs
import Swmm5Plus.Geometry
/-!
# Storage units (`storage_geometry.f90`) and irregular channels (`irregular_channel.f90`)

**Functional storage**, plan area `A(d) = C + a·d^B`, volume `V(d) = C·d + a/(B+1)·d^(B+1)`.

* `func_exp0_roundtrip`: for `B = 0` the code's `depth = volume / (C + a)` undoes `V`.
* `func_quadratic_roundtrip`: for `B = 1` the code's quadratic root
  `(−C + √(C² + 4·(a/2)·V)) / (2·(a/2))` undoes `V` whenever `a > 0`.
* **Finding 21** `func_quadratic_zero_coeff`: for `B = 1` and `a = 0` (a constant plan area `C`)
  the same root is `0/0`: numerator and denominator are both zero. In IEEE arithmetic that is NaN,
  and gfortran's `min(NaN, fulldepth)` returns `fulldepth`, so the storage reports itself full.
  The true depth is `V/C` (`func_zero_coeff_true_depth`). EPA's `node.c` takes the `aCoeff <= 0`
  case separately.

**Tabular storage.** The volume column is the trapezoid integral of the area table (as in EPA's
`table_getArea`), but depth is then recovered by *linear* interpolation of depth against volume.
Within one table interval the true volume is quadratic in depth.
* `tabular_chord_gap`: the chord lies above the true volume by `s·t·(Δ − t)/2`, where `s` is the
  slope of area with depth, `t` the distance into the interval and `Δ` its length.
* `tabular_chord_gap_le`: the gap is at most `s·Δ²/8 = (A₂ − A₁)·Δ/8`. Observation, not a finding:
  it is a table-resolution difference from EPA, which integrates the quadratic.

**Irregular channels.**
* **Finding 22** `irregular_hydradius_uses_width`: `irregular_perimeter_and_hydradius_from_depth`
  looks the hydraulic radius up in the *top-width* table, so the coded hydraulic radius is
  `(T/Tmax)·R_full`. At zero depth it is `(b/Tmax)·R_full`, not 0.
* **Finding 22** `irregular_topwidth_overfull_is_depth`: above full the top width is set to the
  above-full *depth*.
-/
namespace Swmm5Plus

/-! ## Functional storage (storage_geometry.f90 43-100) -/

def funcVolume1 (C a d : Rat) : Rat := C * d + (a / 2) * (d * d)

theorem func_exp0_roundtrip (C a d : Rat) (h : C + a ≠ 0) :
    ((C + a) * d) / (C + a) = d := by grind

/-- `aExpon == 1`: `aa = aCoeff/2`, `depth = (-bb + sqrt(bb**2 + 4*aa*vv)) / (2*aa)`.
The square root is passed in as `q ≥ 0` with `q² = C² + 4·(a/2)·V`. -/
theorem func_quadratic_roundtrip (C a d q : Rat) (hC : 0 ≤ C) (ha : 0 < a) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hqq : q * q = C * C + 4 * (a / 2) * funcVolume1 C a d) :
    (-C + q) / (2 * (a / 2)) = d := by
  have hroot : q = C + a * d := by
    apply sq_inj_nonneg hq (by have := Rat.mul_nonneg (Rat.le_of_lt ha) hd; grind)
    rw [hqq]; unfold funcVolume1; grind
  rw [hroot]
  have ha0 : a ≠ 0 := by grind
  grind

/-- Finding 21: with `aCoeff = 0` the quadratic branch is `0/0`. -/
theorem func_quadratic_zero_coeff (C V q : Rat) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hqq : q * q = C * C + 4 * ((0 : Rat) / 2) * V) :
    -C + q = 0 ∧ 2 * ((0 : Rat) / 2) = 0 := by
  have : q = C := sq_inj_nonneg hq hC (by grind)
  constructor <;> grind

/-- The depth the code should have found: a constant plan area `C` holds `V` at `V/C`. -/
theorem func_zero_coeff_true_depth (C V : Rat) (hC : 0 < C) :
    funcVolume1 C 0 (V / C) = V := by
  unfold funcVolume1
  have : C ≠ 0 := by grind
  grind

/-! ## Tabular storage: linear depth-from-volume against the integrated volume table -/

/-- True volume a distance `t` into an interval that starts at area `A1` and gains `s` of area per
metre (trapezoid integral, as EPA `table_getArea`). -/
def trueVol (V1 A1 s t : Rat) : Rat := V1 + A1 * t + s * (t * t) / 2

/-- The chord through the interval's end points, which SWMM5+ interpolates. -/
def chordVol (V1 A1 s Δ t : Rat) : Rat := V1 + (A1 * Δ + s * (Δ * Δ) / 2) * t / Δ

theorem tabular_chord_gap (V1 A1 s Δ t : Rat) (hΔ : Δ ≠ 0) :
    chordVol V1 A1 s Δ t - trueVol V1 A1 s t = s * t * (Δ - t) / 2 := by
  unfold chordVol trueVol; grind

theorem tabular_chord_gap_le (V1 A1 s Δ t : Rat) (hΔ : Δ ≠ 0) (hs : 0 ≤ s) :
    chordVol V1 A1 s Δ t - trueVol V1 A1 s t ≤ s * (Δ * Δ) / 8 := by
  rw [tabular_chord_gap V1 A1 s Δ t hΔ]
  -- s·Δ²/8 − s·t(Δ−t)/2 = s·(Δ − 2t)²/8 ≥ 0
  have e : s * (Δ * Δ) / 8 - s * t * (Δ - t) / 2 = s * ((Δ - 2 * t) * (Δ - 2 * t)) / 8 := by grind
  have : 0 ≤ s * ((Δ - 2 * t) * (Δ - 2 * t)) / 8 := by
    have := Rat.mul_nonneg hs (sq_nonneg' (Δ - 2 * t))
    have h8 : (0 : Rat) ≤ 1 / 8 := by decide +kernel
    have := Rat.mul_nonneg this h8
    grind
  grind

/-! ## Irregular channels (irregular_channel.f90 90-226) -/

/-- As coded: `thisTable => transectTableDepthR(:,:,tt_width)`, then
`hydradius = lookup(depth/fulldepth) * tr_hydRadiusFull`. -/
def irrHydRadiusCode (widthNorm rFull : Rat) : Rat := widthNorm * rFull
def irrHydRadiusTrue (rNorm rFull : Rat) : Rat := rNorm * rFull

/-- At zero depth the hydraulic-radius table gives 0, but the top-width table gives the bottom
width over the top width, so the coded hydraulic radius stays at `(b/Tmax)·R_full`. -/
theorem irregular_hydradius_uses_width (b Tmax rFull : Rat) (hb : 0 < b) (hT : 0 < Tmax)
    (hr : 0 < rFull) :
    irrHydRadiusCode (b / Tmax) rFull > 0 ∧ irrHydRadiusTrue 0 rFull = 0 := by
  unfold irrHydRadiusCode irrHydRadiusTrue
  constructor
  · exact Rat.mul_pos (div_pos' hb hT) hr
  · grind

/-- Engine values for transect T1 (4 m bottom, 10 m top, 1 m deep) at 0.124 m depth: the width
table gives 0.474, the hydraulic-radius table 0.167, with `R_full = 0.675 m`, so the coded radius is
2.8 times the table's. -/
theorem irregular_example :
    irrHydRadiusCode (474/1000) (675/1000) / irrHydRadiusTrue (167/1000) (675/1000) > 28/10 := by
  unfold irrHydRadiusCode irrHydRadiusTrue; decide +kernel

/-- Above full: `topwidth(thisP) = llgeo_openchannel_depth_above_full_pure(thisP)`, i.e. the depth
`Dfull + (V − Vfull)/(L·Bmax)`; the top width of a channel continued by vertical walls is `Bmax`. -/
def irrTopwidthOverfullCode (Df Vf L Bm V : Rat) : Rat := Df + (V - Vf) / (L * Bm)

theorem irregular_topwidth_overfull_is_depth :
    irrTopwidthOverfullCode 1 0 1 10 (7/1000) = 10007/10000 := by
  unfold irrTopwidthOverfullCode; decide +kernel

end Swmm5Plus
