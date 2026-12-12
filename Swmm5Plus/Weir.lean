import Swmm5Plus.Junction
/-!
# Weir and orifice derivatives for the junction solver

A weir or orifice next to a junction branch gives the junction its `dQ/dH` by a forward
finite difference (weir_elements.f90 `weir_toplevel`, `setting%Weir%delta = 0.01`):
```fortran
faceR(iupf,fr_Head_d) = faceR(iupf,fr_Head_d) + setting%Weir%delta
call weir_compute (eIdx, .true.)
elemSR(eIdx,esr_Weir_dQdH_upstream) = elemR(eIdx,er_Flowrate)
...
elemSR(eIdx,esr_Weir_dQdH_upstream) = (elemSR(eIdx,esr_Weir_dQdH_upstream) - elemR(eIdx,er_Flowrate)) / setting%Weir%delta
```
The sign is right exactly when the flow formula is monotone: non-decreasing in the upstream
head, non-increasing in the downstream head.

* `weirQ_mono_up`, `weirQ_anti_dn`: the weir flow as SWMM5+ assembles it — head and direction
  from `max`/`min` of the face heads (common_elements.f90), effective head over the crest, and the
  Villemonte factor applied when the downstream head is above the crest — is monotone in both
  heads for ANY crest formula `f` that is non-decreasing with `f 0 = 0`, and ANY submergence factor
  `S` that is non-increasing on `(0,1]` with values in `[0,1]` and `S 1 = 0`. Plain transverse,
  V-notch, trapezoidal and side-flow formulas qualify; `(1 − r^1.5)^0.385` qualifies.
* `weir_branch_terms_nonpos`: then both finite-difference branch terms the junction sees are
  `≤ 0`, which is the hypothesis `dQdHb ≤ 0` of `dH_sign_bound`, discharged.
* Where it fails:
  - `contracted_weir_not_monotone`: with end contractions the crest length is
    `max(0, L − 0.1·Nc·h)` (weir_elements.f90, same as EPA SWMM link.c 2367), and
    `(L − a·h)·h^1.5` falls once `h > 0.6·L/a`. For `L = 1 m`, two contractions, `h = 4 m`, a
    0.02 m rise in head lowers the flow. The finite difference is negative.
  - `side_orifice_jump_down`: a side orifice switches from submerged-weir flow to orifice flow
    at the crown. With tailwater at 98% of the opening the flow DROPS by about 23% across
    the switch, so a finite difference straddling the crown is negative. EPA SWMM 5.2.4 has the
    same two formulas (link.c 1927-1932, 1961-1971) but uses analytic `dqdh` on each piece, so it
    never sees the drop in its derivative.

The weir crest finding is at the end of this file.
-/
namespace Swmm5Plus

/-! ## Monotone weir flow -/

/-- Forward-flow magnitude with high head `a` and low head `b` (both elevations). -/
def weirG (f S : Rat → Rat) (zc a b : Rat) : Rat :=
  (if b > zc then S ((b - zc) / (a - zc)) else 1) * (if a ≤ zc then 0 else f (a - zc))

/-- common_head_and_flowdirection_singular + weir_effective_head_delta (non-surcharged, no
flap gate) + weir_non_surcharge_flow with the submergence correction. -/
def weirQ (f S : Rat → Rat) (zc hu hd : Rat) : Rat :=
  let H := maxR hu hd                                   -- Head = max(Up, Dn)
  let Hd := minR hu hd                                  -- NominalDSHead = min(Up, Dn)
  let dir : Rat := if hu - hd ≥ 0 then 1 else -1         -- sign(oneR, Up - Dn)
  let he := if H ≤ zc then 0 else H - zc                 -- EffectiveHeadDelta
  let sub := if Hd > zc then S ((Hd - zc) / (H - zc)) else 1
  sub * (dir * f he)

structure WeirLaw (f S : Rat → Rat) : Prop where
  f0 : f 0 = 0
  fnn : ∀ x, 0 ≤ x → 0 ≤ f x
  fmono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y
  Snn : ∀ r, 0 < r → r ≤ 1 → 0 ≤ S r
  Sle : ∀ r, 0 < r → r ≤ 1 → S r ≤ 1
  Smono : ∀ r1 r2, 0 < r1 → r1 ≤ r2 → r2 ≤ 1 → S r2 ≤ S r1
  S1 : S 1 = 0

theorem ratio_pos {b x : Rat} (hb : 0 < b) (hx : 0 < x) : 0 < b / x := div_pos' hb hx

theorem ratio_le_one {b x : Rat} (hb : 0 < b) (hbx : b ≤ x) : b / x ≤ 1 := by
  have hx : 0 < x := by grind
  have e : 1 - b / x = (x - b) / x := by grind
  have : 0 ≤ (x - b) / x := div_nonneg' (by grind) hx
  grind

theorem ratio_anti {b x1 x2 : Rat} (hb : 0 < b) (hx : 0 < x1) (h12 : x1 ≤ x2) : b / x2 ≤ b / x1 := by
  have hx2 : 0 < x2 := by grind
  have e : b / x1 - b / x2 = b * (x2 - x1) / (x1 * x2) := by grind
  have : 0 ≤ b * (x2 - x1) / (x1 * x2) :=
    div_nonneg' (Rat.mul_nonneg (Rat.le_of_lt hb) (by grind)) (Rat.mul_pos hx hx2)
  grind

theorem ratio_mono {b1 b2 x : Rat} (hx : 0 < x) (h12 : b1 ≤ b2) : b1 / x ≤ b2 / x := by
  have e : b2 / x - b1 / x = (b2 - b1) / x := by grind
  have : 0 ≤ (b2 - b1) / x := div_nonneg' (by grind) hx
  grind

theorem weirG_nonneg {f S : Rat → Rat} (L : WeirLaw f S) (zc a b : Rat) (hba : b ≤ a) :
    0 ≤ weirG f S zc a b := by
  unfold weirG
  have h2 : 0 ≤ (if a ≤ zc then 0 else f (a - zc)) := by
    split
    · grind
    · exact L.fnn _ (by grind)
  have h1 : 0 ≤ (if b > zc then S ((b - zc) / (a - zc)) else 1) := by
    split
    · exact L.Snn _ (ratio_pos (by grind) (by grind)) (ratio_le_one (by grind) (by grind))
    · grind
  exact Rat.mul_nonneg h1 h2

theorem weirG_diag {f S : Rat → Rat} (L : WeirLaw f S) (zc a : Rat) : weirG f S zc a a = 0 := by
  unfold weirG
  by_cases h : a > zc
  · rw [if_pos h]
    have : (a - zc) / (a - zc) = 1 := by have : a - zc ≠ 0 := by grind
                                         grind
    rw [this, L.S1]; grind
  · rw [if_neg h, if_pos (by grind)]; grind

theorem mul_le_mul_nn {a1 a2 b1 b2 : Rat} (ha : 0 ≤ a1) (hb : 0 ≤ b1) (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 := by
  have x := Rat.mul_le_mul_of_nonneg_left h2 ha
  have y : b2 * a1 ≤ b2 * a2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind)
  grind

/-- Raising the high head never lowers the forward flow. -/
theorem weirG_mono_a {f S : Rat → Rat} (L : WeirLaw f S) (zc a1 a2 b : Rat)
    (hb : b ≤ a1) (h : a1 ≤ a2) : weirG f S zc a1 b ≤ weirG f S zc a2 b := by
  unfold weirG
  by_cases hbz : b > zc
  · rw [if_pos hbz, if_pos hbz, if_neg (by grind), if_neg (by grind)]
    have r1 := ratio_pos (b := b - zc) (x := a1 - zc) (by grind) (by grind)
    have hS : S ((b - zc) / (a1 - zc)) ≤ S ((b - zc) / (a2 - zc)) :=
      L.Smono _ _ (ratio_pos (by grind) (by grind)) (ratio_anti (by grind) (by grind) (by grind))
        (ratio_le_one (by grind) (by grind))
    exact mul_le_mul_nn (L.Snn _ r1 (ratio_le_one (by grind) (by grind))) (L.fnn _ (by grind)) hS
      (L.fmono _ _ (by grind) (by grind))
  · rw [if_neg hbz, if_neg hbz]
    have : (if a1 ≤ zc then 0 else f (a1 - zc)) ≤ (if a2 ≤ zc then 0 else f (a2 - zc)) := by
      split
      · split
        · grind
        · exact L.fnn _ (by grind)
      · rw [if_neg (by grind)]; exact L.fmono _ _ (by grind) (by grind)
    grind

/-- Raising the low head never raises the forward flow. -/
theorem weirG_anti_b {f S : Rat → Rat} (L : WeirLaw f S) (zc a b1 b2 : Rat)
    (h : b1 ≤ b2) (hb : b2 ≤ a) : weirG f S zc a b2 ≤ weirG f S zc a b1 := by
  unfold weirG
  have hF : 0 ≤ (if a ≤ zc then 0 else f (a - zc)) := by
    split
    · grind
    · exact L.fnn _ (by grind)
  have hsub : (if b2 > zc then S ((b2 - zc) / (a - zc)) else 1)
            ≤ (if b1 > zc then S ((b1 - zc) / (a - zc)) else 1) := by
    by_cases h2 : b2 > zc
    · rw [if_pos h2]
      by_cases h1 : b1 > zc
      · rw [if_pos h1]
        exact L.Smono _ _ (ratio_pos (by grind) (by grind)) (ratio_mono (by grind) (by grind))
          (ratio_le_one (by grind) (by grind))
      · rw [if_neg h1]; exact L.Sle _ (ratio_pos (by grind) (by grind)) (ratio_le_one (by grind) (by grind))
    · rw [if_neg h2, if_neg (by grind)]; exact Rat.le_refl
  have := Rat.mul_le_mul_of_nonneg_left hsub hF
  grind

theorem weirQ_fwd {f S : Rat → Rat} (L : WeirLaw f S) (zc hu hd : Rat) (h : hd ≤ hu) :
    weirQ f S zc hu hd = weirG f S zc hu hd := by
  have hmax : maxR hu hd = hu := by unfold maxR; rw [if_pos h]
  have hmin : minR hu hd = hd := by unfold minR; split <;> grind
  unfold weirQ weirG; rw [hmax, hmin]; dsimp only
  rw [if_pos (show hu - hd ≥ 0 by grind)]
  by_cases hz : hu ≤ zc
  · rw [if_pos hz, if_pos hz, L.f0]; grind
  · rw [if_neg hz, if_neg hz]; grind

theorem weirQ_rev {f S : Rat → Rat} (L : WeirLaw f S) (zc hu hd : Rat) (h : hu < hd) :
    weirQ f S zc hu hd = -weirG f S zc hd hu := by
  have hmax : maxR hu hd = hd := by unfold maxR; rw [if_neg (by grind)]
  have hmin : minR hu hd = hu := by unfold minR; rw [if_pos (by grind)]
  unfold weirQ weirG; rw [hmax, hmin]; dsimp only
  rw [if_neg (show ¬ hu - hd ≥ 0 by grind)]
  by_cases hz : hd ≤ zc
  · rw [if_pos hz, if_pos hz, L.f0]; grind
  · rw [if_neg hz, if_neg hz]; grind

/-- **Monotone in the upstream head.** -/
theorem weirQ_mono_up {f S : Rat → Rat} (L : WeirLaw f S) (zc hd hu1 hu2 : Rat) (h : hu1 ≤ hu2) :
    weirQ f S zc hu1 hd ≤ weirQ f S zc hu2 hd := by
  by_cases h1 : hd ≤ hu1
  · rw [weirQ_fwd L _ _ _ h1, weirQ_fwd L _ _ _ (by grind)]
    exact weirG_mono_a L zc hu1 hu2 hd h1 h
  · by_cases h2 : hd ≤ hu2
    · rw [weirQ_rev L _ _ _ (by grind), weirQ_fwd L _ _ _ h2]
      have := weirG_nonneg L zc hd hu1 (by grind)
      have := weirG_nonneg L zc hu2 hd h2
      grind
    · rw [weirQ_rev L _ _ _ (by grind), weirQ_rev L _ _ _ (by grind)]
      have := weirG_anti_b L zc hd hu1 hu2 h (by grind)
      grind

/-- **Anti-monotone in the downstream head.** -/
theorem weirQ_anti_dn {f S : Rat → Rat} (L : WeirLaw f S) (zc hu hd1 hd2 : Rat) (h : hd1 ≤ hd2) :
    weirQ f S zc hu hd2 ≤ weirQ f S zc hu hd1 := by
  by_cases h2 : hd2 ≤ hu
  · rw [weirQ_fwd L _ _ _ h2, weirQ_fwd L _ _ _ (by grind)]
    exact weirG_anti_b L zc hu hd1 hd2 h h2
  · by_cases h1 : hd1 ≤ hu
    · rw [weirQ_rev L _ _ _ (by grind), weirQ_fwd L _ _ _ h1]
      have := weirG_nonneg L zc hd2 hu (by grind)
      have := weirG_nonneg L zc hu hd1 h1
      grind
    · rw [weirQ_rev L _ _ _ (by grind), weirQ_rev L _ _ _ (by grind)]
      have := weirG_mono_a L zc hd1 hd2 hu (by grind) h
      grind

/-- weir_toplevel's finite difference, `(Q(H + δ) − Q(H)) / δ`. -/
def fdiff (Qp Q δ : Rat) : Rat := (Qp - Q) / δ

/-- **Discharges the junction hypothesis for weirs.** A weir downstream of a junction branch
(branchsign −1, derivative in its upstream head) and a weir upstream of one (branchsign +1,
derivative in its downstream head) both contribute `≤ 0` to `Σ s·dQ/dH`. -/
theorem weir_branch_terms_nonpos {f S : Rat → Rat} (L : WeirLaw f S) (zc hu hd δ : Rat) (hδ : 0 < δ) :
    (-1 : Rat) * fdiff (weirQ f S zc (hu + δ) hd) (weirQ f S zc hu hd) δ ≤ 0 ∧
    (1 : Rat) * fdiff (weirQ f S zc hu (hd + δ)) (weirQ f S zc hu hd) δ ≤ 0 := by
  have a := weirQ_mono_up L zc hd hu (hu + δ) (by grind)
  have b := weirQ_anti_dn L zc hu hd (hd + δ) (by grind)
  unfold fdiff
  constructor
  · have := div_nonneg' (by grind : 0 ≤ weirQ f S zc (hu + δ) hd - weirQ f S zc hu hd) hδ; grind
  · have := div_nonneg' (by grind : 0 ≤ weirQ f S zc hu hd - weirQ f S zc hu (hd + δ)) hδ
    have e : (weirQ f S zc hu (hd + δ) - weirQ f S zc hu hd) / δ
           = -((weirQ f S zc hu hd - weirQ f S zc hu (hd + δ)) / δ) := by grind
    grind

/-! ## Where monotonicity fails -/

/-- Contracted transverse weir, `Q = C·max(0, L − 0.1·Nc·h)·h^1.5`, written with `h = t²` so that
`h^1.5 = t³` is rational. `L = 1 m`, `Nc = 2` (`a = 0.2`), `C = 1`. Head `t = 2` (`h = 4 m`) against
`t = 2.005` (`h = 4.020025 m`): the higher head carries LESS flow, so the finite difference is
negative. Exact rational arithmetic, checked by the kernel. -/
theorem contracted_weir_not_monotone :
    (maxR (1 - 1/5 * (401/200)^2) 0) * (401/200)^3 < (maxR (1 - 1/5 * 2^2) 0) * 2^3 := by
  unfold maxR; decide +kernel

/-- Side orifice at the crown (orifice_elements.f90 `orifice_flow` and
`orifice_submergence_correction`). In units of `Cd·A·√(g·D)`:
weir side `(1 − r^1.5)^0.385` with `f = 1`; orifice side `√(2·(1 − r))`, `r` = tailwater depth
over the crest divided by the opening `D`. Take `r = (99/100)²`, so `r^1.5 = (99/100)³` exactly.
Raising both sides to the power 200 (`0.385 = 77/200`, `0.5 = 100/200`; both sides are positive),
the weir side wins: `(1 − r^1.5)^77 > (2(1 − r))^100`. So the flow just below the crown exceeds
the flow just above it, about 0.258 against 0.199. -/
theorem side_orifice_jump_down :
    (2 * (1 - (99/100 : Rat)^2))^100 < (1 - (99/100 : Rat)^3)^77 := by
  decide +kernel

/-! ## Finding: the weir crest rises on every call when the setting is below 1 -/

/-- weir_elements.f90 356, inside `weir_effective_head_delta`, where `Zcrest` is a pointer to
the stored `elemSR(eIdx,esr_Weir_Zcrest)`:
`Zcrest = Zcrest + (oneR - CurrentSetting) * EffectiveFullDepth`,
with `EffectiveFullDepth = FullDepth * CurrentSetting` (weir_set_setting). -/
def crestAfter (zc0 s D : Rat) : Nat → Rat
  | 0 => zc0
  | n + 1 => crestAfter zc0 s D n + (1 - s) * (D * s)

/-- EPA SWMM 5.2.4 link.c 2255, on a LOCAL `hcrest`, every call:
`hcrest += (1.0 - Link[j].setting) * Link[j].xsect.yFull;` -/
def crestSWMM5 (zc0 s D : Rat) : Rat := zc0 + (1 - s) * D

theorem crestAfter_closed (zc0 s D : Rat) (n : Nat) :
    crestAfter zc0 s D n = zc0 + n * ((1 - s) * (D * s)) := by
  induction n with
  | zero => simp [crestAfter]; grind
  | succ k ih => simp only [crestAfter]; rw [ih]; push_cast; grind

/-- With the setting strictly between 0 and 1 the stored crest climbs without bound: after
`n` calls with `n·s·(1−s) ≥ 1` it is at or above the crown `zc0 + D`. `weir_toplevel` runs at
least once per RK stage (runge_kutta2.f90 210), so at `s = 1/2` that is 4 calls, two time steps. -/
theorem crest_reaches_crown (zc0 s D : Rat) (n : Nat) (hD : 0 ≤ D)
    (hn : 1 ≤ (n : Rat) * (s * (1 - s))) :
    zc0 + D ≤ crestAfter zc0 s D n := by
  rw [crestAfter_closed]
  have : D * 1 ≤ D * ((n : Rat) * (s * (1 - s))) := Rat.mul_le_mul_of_nonneg_left hn hD
  grind

theorem crest_half_open_two_steps (zc0 D : Rat) (hD : 0 ≤ D) :
    zc0 + D ≤ crestAfter zc0 (1/2) D 4 :=
  crest_reaches_crown zc0 (1/2) D 4 hD (by decide +kernel)

/-- Even on the first call the offset is `(1−s)·s·D`, not EPA SWMM's `(1−s)·D`: they agree only
if `s = 1` (fully open) or `D = 0`. -/
theorem crest_first_call_differs (zc0 s D : Rat) (hs : s ≠ 1) (hD : D ≠ 0) :
    crestAfter zc0 s D 1 ≠ crestSWMM5 zc0 s D := by
  simp only [crestAfter, crestSWMM5]
  intro h
  have : (1 - s) * D * (s - 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with h1 | h1
  · rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> grind
  · grind

end Swmm5Plus
