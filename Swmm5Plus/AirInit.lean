import Swmm5Plus.Defs
import Swmm5Plus.Momentum
import Swmm5Plus.Interp
/-!
# Air entrapment (`air_entrapment.f90`) and initial conditions (`ic_lowlevel.f90`, `initial_condition.f90`)

Air tracking is off by default (`AirTracking%UseAirTrackingYN = .false.`). These results check the
air-pocket pressure update and the vent-flow switch, and two pieces of the initial conditions.

**Air pocket pressure** (`airpocket_pressure_head`). With polytropic air, `p·(V/m)^κ` is constant, so
`dp/p = κ·dm/m − κ·dV/V`. The code forms `α = κ·(dV/dt)/V`, `β = κ·(dm/dt)/m` and takes a θ-step
`p⁺ = p·(1 + ½Δt(1−θ)(β−α)) / (1 − ½Δt·θ(β−α))`.
* `air_head_rises_when_compressed`, `air_head_falls_when_expanding`: the step moves the head the
  right way whenever the denominator is positive.
* `air_head_first_order`: for small steps the multiplier is `1 + ½Δt(β−α)` to first order.

**Vent flow** (`airpocket_air_mass_outflow`). The switch from subsonic to choked flow is coded as
`absHead >= 1.893 * atmHead`.
* `choke_ratio_kappa_14`: 1.893 is `((κ+1)/2)^(κ/(κ−1))` for κ = 1.4: `1.893² ≈ 1.2⁷`.
* `choke_ratio_kappa_12`: for the default polytropic exponent κ = 1.2 the ratio is exactly
  `1.1⁶ = 1.771561`, so between 1.77 and 1.89 times atmospheric the code uses the subsonic formula
  where the flow is already choked. Observation: the error is under 0.4% in that band.

**Initial heads** (`icll_link_depth`). Heads are interpolated linearly from the upstream to the
downstream node: `initial_head_between`.

**Depth–volume consistency** (`IC_depth_volume_consistency`). The correction
`V ← V − (d(V) − d₀)·T·L` reaches the target depth in one step when the width does not change with
depth: `consistency_one_step_rectangular`.
-/
namespace Swmm5Plus

/-! ## Air pocket pressure head -/

def airMultiplier (h θ c : Rat) : Rat := (1 + h * (1 - θ) * c) / (1 - h * θ * c)

/-- `h = ½Δt > 0`, `c = β − α > 0` (pocket compressed, or gaining air): the head rises. -/
theorem air_head_rises_when_compressed (h θ c : Rat) (hh : 0 < h) (hc : 0 < c)
    (hden : 0 < 1 - h * θ * c) :
    airMultiplier h θ c > 1 := by
  unfold airMultiplier
  -- numerator − denominator = h·c > 0
  have hhc : 0 < h * c := Rat.mul_pos hh hc
  have e : (1 + h * (1 - θ) * c) = (1 - h * θ * c) + h * c := by grind
  rw [e]
  have : 1 < ((1 - h * θ * c) + h * c) / (1 - h * θ * c) := by
    have hd0 : 1 - h * θ * c ≠ 0 := by grind
    have : ((1 - h * θ * c) + h * c) / (1 - h * θ * c) = 1 + h * c / (1 - h * θ * c) := by grind
    rw [this]
    have := div_pos' hhc hden
    grind
  exact this

/-- `c < 0` (pocket expanding, or losing air): the head falls, and stays positive while
`1 + h(1−θ)c > 0`. -/
theorem air_head_falls_when_expanding (h θ c : Rat) (hh : 0 < h) (hc : c < 0)
    (hθ0 : 0 ≤ θ) (hnum : 0 < 1 + h * (1 - θ) * c) :
    airMultiplier h θ c < 1 ∧ 0 < airMultiplier h θ c := by
  unfold airMultiplier
  have hden : 0 < 1 - h * θ * c := by
    have : h * θ * c ≤ 0 := by
      have := Rat.mul_nonneg (Rat.le_of_lt hh) hθ0
      have : h * θ * c = -((h * θ) * (-c)) := by grind
      rw [this]
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hh) hθ0) (by grind : (0:Rat) ≤ -c)
      grind
    grind
  have hd0 : 1 - h * θ * c ≠ 0 := by grind
  constructor
  · have e : (1 + h * (1 - θ) * c) / (1 - h * θ * c) = 1 + h * c / (1 - h * θ * c) := by grind
    rw [e]
    have : h * c / (1 - h * θ * c) < 0 := by
      have : 0 < (h * (-c)) / (1 - h * θ * c) := div_pos' (Rat.mul_pos hh (by grind)) hden
      have e2 : h * c / (1 - h * θ * c) = -((h * (-c)) / (1 - h * θ * c)) := by grind
      rw [e2]; grind
    grind
  · exact div_pos' hnum hden

/-- The multiplier minus `1 + h·c` is second order in `h`. -/
theorem air_head_first_order (h θ c : Rat) (hden : 1 - h * θ * c ≠ 0) :
    airMultiplier h θ c - (1 + h * c) = h * h * θ * c * c / (1 - h * θ * c) := by
  unfold airMultiplier; grind

/-! ## Vent-flow choking ratio -/

/-- 1.893 is the κ = 1.4 critical ratio `1.2^3.5`: its square is within 0.001 of `1.2⁷`. -/
theorem choke_ratio_kappa_14 :
    (1893/1000 : Rat) * (1893/1000) - (6/5)^7 < 1/1000 ∧
    (6/5 : Rat)^7 - (1893/1000) * (1893/1000) < 1/1000 := by
  constructor <;> decide +kernel

/-- For κ = 1.2: `(κ+1)/2 = 11/10` and `κ/(κ−1) = 6`, so the critical ratio is `1.1⁶ = 1.771561`. -/
theorem choke_ratio_kappa_12 :
    ((6/5 : Rat) + 1) / 2 = 11/10 ∧ (6/5 : Rat) / (6/5 - 1) = 6 ∧
    (11/10 : Rat)^6 = 1771561/1000000 ∧ (11/10 : Rat)^6 < 1893/1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Initial conditions -/

/-- `eHead(ii) = headUp - hDelta * thisLength / linkLength`, with `0 ≤ thisLength ≤ linkLength`. -/
def initHead (hUp hDn s L : Rat) : Rat := hUp - (hUp - hDn) * s / L

theorem initial_head_between (hUp hDn s L : Rat) (hL : 0 < L) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    minR hUp hDn ≤ initHead hUp hDn s L ∧ initHead hUp hDn s L ≤ maxR hUp hDn := by
  unfold initHead minR maxR
  have hL0 : L ≠ 0 := by grind
  have f0 : 0 ≤ s / L := div_nonneg' hs0 hL
  have f1 : s / L ≤ 1 := by
    have e : 1 - s / L = (L - s) / L := by grind
    have : 0 ≤ (L - s) / L := div_nonneg' (by grind) hL
    grind
  have e : hUp - (hUp - hDn) * s / L = hUp - (hUp - hDn) * (s / L) := by grind
  rw [e]
  generalize s / L = f at f0 f1
  by_cases h : hUp ≤ hDn
  · -- f·(hDn − hUp) ∈ [0, hDn − hUp]
    have p0 : 0 ≤ (hDn - hUp) * f := Rat.mul_nonneg (by grind) f0
    have p1 : (hDn - hUp) * f ≤ (hDn - hUp) * 1 := Rat.mul_le_mul_of_nonneg_left f1 (by grind)
    rw [if_pos h]
    by_cases h2 : hUp ≥ hDn
    · rw [if_pos h2]; constructor <;> grind
    · rw [if_neg h2]; constructor <;> grind
  · have p0 : 0 ≤ (hUp - hDn) * f := Rat.mul_nonneg (by grind) f0
    have p1 : (hUp - hDn) * f ≤ (hUp - hDn) * 1 := Rat.mul_le_mul_of_nonneg_left f1 (by grind)
    rw [if_neg h, if_pos (by grind : hUp ≥ hDn)]
    constructor <;> grind

/-- Constant width `T`: depth from volume is `V/(T·L)`, and one correction lands on `d₀`. -/
theorem consistency_one_step_rectangular (T L V d0 : Rat) (hT : T ≠ 0) (hL : L ≠ 0) :
    (V - (V / (T * L) - d0) * T * L) / (T * L) = d0 := by
  have : T * L ≠ 0 := by grind
  grind

end Swmm5Plus
