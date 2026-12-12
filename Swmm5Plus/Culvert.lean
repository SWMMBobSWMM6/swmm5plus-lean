import Swmm5Plus.Defs
import Swmm5Plus.Geometry
/-!
# Culvert inlet control (`culvert_elements.f90`) and pump switching (`pump_elements.f90`)

Neither element can run to the end in this commit: `culvert_toplevel` stops at crash point 2209873
("Need computation of downstream energy head out of culvert") and pump types 1, 3 and the ideal pump
stop before returning (finding 9). These results check the parts that are written.

The FHWA inlet-control forms, with `Ku` the unit factor, `A` and `D` the full area and depth, `h` the
inlet head over the invert and `s` the slope-correction factor (`SCF`, −0.5 or +0.7 when mitred):
* submerged: `h/D = c·(Ku·Q/(A·√D))² + Y + s·S`;
* unsubmerged form 2: `h/D = K·(Ku·Q/(A·√D))^M`.

* `culvert_submerged_inverse`: `culvert_QIC_submerged_eq` inverts the submerged form.
* `culvert_submergence_threshold`: the submergence head `H1s = D·(16c + Y + s·S)` in
  `culvert_isSubmerged` is where the submerged form gives `Ku·Q/(A·√D) = 4`, the FHWA boundary.
* `culvert_form2_inverse`: `culvert_QIC_unsubmerged_form2` inverts form 2.
* `culvert_transition_ends`, `culvert_transition_between`: the transition blend meets the
  unsubmerged flow at `H1u` and the submerged flow at `H1s`, and stays between them.
* The coefficient table (`culvert_parameter_values`, 57 rows of form, K, M, c, Y) matches EPA
  SWMM 5.1.13's `culvert.c` entry for entry (checked by script, not in Lean).
* `pump_rampup_le`: the start-up ramp never raises the flow above the curve value.
-/
namespace Swmm5Plus

/-- `outvalue = (Afull * sqrt(Dfull) / kUnit) * sqrt(((Dinlet/Dfull) - Ycoef - SCF*slope) / Ccoef)`,
with `r = √D` and `q` the second square root. -/
theorem culvert_submerged_inverse (A D r Ku c Y sS h q : Rat) (hA : A ≠ 0) (hr : r ≠ 0)
    (hK : Ku ≠ 0) (hc : c ≠ 0) (hqq : q * q = (h / D - Y - sS) / c) :
    let Q := (A * r / Ku) * q
    c * ((Ku * Q / (A * r)) * (Ku * Q / (A * r))) + Y + sS = h / D := by
  intro Q
  have e : Ku * Q / (A * r) = q := by
    simp only [Q]
    have : A * r ≠ 0 := by grind
    grind
  rw [e, hqq]; grind

/-- At `h/D = 16c + Y + s·S` the submerged form gives `Ku·Q/(A·√D) = q = 4`. -/
theorem culvert_submergence_threshold (c Y sS q : Rat) (hc : 0 < c) (hq : 0 ≤ q)
    (hqq : q * q = ((16 * c + Y + sS) - Y - sS) / c) : q = 4 := by
  have hc0 : c ≠ 0 := by grind
  have : q * q = 4 * 4 := by rw [hqq]; grind
  exact sq_inj_nonneg hq (by decide) this

/-- `outvalue = (Afull * sqrt(Dfull) / kUnit) * (Dinlet / (Dfull * Kcoef)) ** (1/Mcoef)`, with `p` the
power, `pM = p^M`: the result satisfies form 2. -/
theorem culvert_form2_inverse (A D r Ku K h p pM : Rat) (hA : A ≠ 0) (hr : r ≠ 0) (hK : Ku ≠ 0)
    (hD : D ≠ 0) (hKK : K ≠ 0) (hpM : pM = h / (D * K)) :
    let Q := (A * r / Ku) * p
    Ku * Q / (A * r) = p ∧ K * pM = h / D := by
  intro Q
  constructor
  · simp only [Q]; have : A * r ≠ 0 := by grind
    grind
  · rw [hpM]; have : D * K ≠ 0 := by grind
    grind

/-- `outvalue = QICu + (QICs - QICu) * (Dinlet + Zbtm - H1u) / (H1s - H1u)`, written with the
inlet head `H = Dinlet + Zbtm`. -/
def culvertTransition (QICu QICs H H1u H1s : Rat) : Rat := QICu + (QICs - QICu) * (H - H1u) / (H1s - H1u)

theorem culvert_transition_ends (QICu QICs H1u H1s : Rat) (h : H1u < H1s) :
    culvertTransition QICu QICs H1u H1u H1s = QICu ∧ culvertTransition QICu QICs H1s H1u H1s = QICs := by
  unfold culvertTransition
  have : H1s - H1u ≠ 0 := by grind
  constructor <;> grind

theorem culvert_transition_between (QICu QICs H H1u H1s : Rat) (h : H1u < H1s)
    (h1 : H1u ≤ H) (h2 : H ≤ H1s) :
    minR QICu QICs ≤ culvertTransition QICu QICs H H1u H1s ∧
    culvertTransition QICu QICs H H1u H1s ≤ maxR QICu QICs := by
  unfold culvertTransition minR maxR
  have hd : 0 < H1s - H1u := by grind
  have hd0 : H1s - H1u ≠ 0 := by grind
  have f0 : 0 ≤ (H - H1u) / (H1s - H1u) := div_nonneg' (by grind) hd
  have f1 : (H - H1u) / (H1s - H1u) ≤ 1 := by
    have e : 1 - (H - H1u) / (H1s - H1u) = (H1s - H) / (H1s - H1u) := by grind
    have : 0 ≤ (H1s - H) / (H1s - H1u) := div_nonneg' (by grind) hd
    grind
  have e : QICu + (QICs - QICu) * (H - H1u) / (H1s - H1u) = QICu + (QICs - QICu) * ((H - H1u) / (H1s - H1u)) := by grind
  rw [e]
  generalize (H - H1u) / (H1s - H1u) = f at f0 f1
  by_cases hq : QICu ≤ QICs
  · have p0 : 0 ≤ (QICs - QICu) * f := Rat.mul_nonneg (by grind) f0
    have p1 : (QICs - QICu) * f ≤ (QICs - QICu) * 1 := Rat.mul_le_mul_of_nonneg_left f1 (by grind)
    rw [if_pos hq]
    by_cases h2 : QICu ≥ QICs
    · rw [if_pos h2]; constructor <;> grind
    · rw [if_neg h2]; constructor <;> grind
  · have p0 : 0 ≤ (QICu - QICs) * f := Rat.mul_nonneg (by grind) f0
    have p1 : (QICu - QICs) * f ≤ (QICu - QICs) * 1 := Rat.mul_le_mul_of_nonneg_left f1 (by grind)
    rw [if_neg hq, if_pos (by grind : QICu ≥ QICs)]
    constructor <;> grind

/-- `Flowrate = Flowrate * TimeSinceStartOrShutdown / Rampup_Time` while the time is below the ramp. -/
theorem pump_rampup_le (Q t T : Rat) (hQ : 0 ≤ Q) (ht : 0 ≤ t) (htT : t < T) :
    0 ≤ Q * t / T ∧ Q * t / T ≤ Q := by
  have hT : 0 < T := by grind
  have hT0 : T ≠ 0 := by grind
  constructor
  · exact div_nonneg' (Rat.mul_nonneg hQ ht) hT
  · have e : Q - Q * t / T = Q * (T - t) / T := by grind
    have : 0 ≤ Q * (T - t) / T := div_nonneg' (Rat.mul_nonneg hQ (by grind)) hT
    grind

end Swmm5Plus
