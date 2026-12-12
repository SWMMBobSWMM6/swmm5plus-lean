import Swmm5Plus.Defs
import Swmm5Plus.Interp
import Swmm5Plus.Momentum
/-!
# Time-step control (`timeloop.f90`) and boundary conditions (`boundary_conditions.f90`, `api.c`)

**Time step.** `tl_DT_standard` sets the new step from the old step's CFL. With the CFL
proportional to the step (`CFL = k·dt`, velocities and wave speeds held fixed for the step):

* `dt_standard_cfl_le_hi`: whatever branch is taken, the new step's CFL is at most `CFL_hi`.
* `decrease_never_binds`, `increase_always_binds`, `defaults_meet_conditions`: with the defaults
  (0.6 / 0.5 / 0.4, factors 0.8 and 1.2) the decrease factor never limits anything (the step always
  goes straight to the target) and every increase is exactly ×1.2.
* `roundDT_le`, `roundDT_gt`: `tl_roundoff_DT` only rounds down, and keeps more than 4/5 of any step
  above 0.1 s.
  `roundDT_one_decimal`: the `(1, 5]` branch keeps one decimal, not the two its comment says.

**Boundary conditions.**
* `head_interp_uses_flow_table` (finding 16): `bc_interpolate_timeseries` tests the upper time of
  the *flow* table even for head BCs.
* `limiter_exit_le` / `limiter_exit_example` (finding 18): the head-inflow limiter exits at the first
  outfall that drains; continuing would never give a larger step.
* `negative_inflow_clipped`, `negative_check_dead` (observation): negative inflows become 0, so the
  error branch after the clamp cannot run.
* `dwf_pattern_zero_ignored`, `dwf_weekend_double` (finding 19): `api_get_flowBC` skips pattern
  index 0 and multiplies the hourly and weekend factors together on weekends.
* `refetch_negative_interval` (finding 15): a re-fetched table whose times run backwards gives a
  negative smallest interval, so `min(smallestTimeInterval, dt)` is negative.
-/
namespace Swmm5Plus

/-! ## `tl_DT_standard` (timeloop.f90 1880-1965), on a check step, outside the vanishing-CFL branch -/

def dtStandard (hi tgt lo inc dec oldDT oldCFL : Rat) : Rat :=
  if oldCFL ≥ hi then oldDT * tgt / oldCFL
  else if oldCFL < lo then minR (oldDT * tgt / oldCFL) (oldDT * inc)
  else if oldCFL > tgt ∧ oldCFL < hi then maxR (oldDT * tgt / oldCFL) (oldDT * dec)
  else oldDT

theorem cfl_at_target (k dt tgt : Rat) (hk : 0 < k) (hdt : 0 < dt) :
    k * (dt * tgt / (k * dt)) = tgt := by
  have : k * dt ≠ 0 := by have := Rat.mul_pos hk hdt; grind
  grind

theorem dt_standard_cfl_le_hi (hi tgt lo inc dec k dt : Rat) (hk : 0 < k) (hdt : 0 < dt)
    (htgt : tgt ≤ hi) (hdec : dec ≤ 1) :
    k * dtStandard hi tgt lo inc dec dt (k * dt) ≤ hi := by
  have hc := cfl_at_target k dt tgt hk hdt
  have hkdt : 0 < k * dt := Rat.mul_pos hk hdt
  unfold dtStandard minR maxR
  by_cases h1 : k * dt ≥ hi
  · rw [if_pos h1]; grind
  · rw [if_neg h1]
    by_cases h2 : k * dt < lo
    · rw [if_pos h2]
      split
      · grind
      · -- the min picked dt*inc, which is below dt*tgt/(k dt)
        rename_i hn
        have : dt * inc < dt * tgt / (k * dt) := by grind
        have := Rat.mul_lt_mul_of_pos_left this hk
        grind
    · rw [if_neg h2]
      split
      · rename_i h3
        split
        · grind
        · -- k*(dt*dec) = dec * CFL ≤ CFL < hi
          have : k * (dt * dec) = dec * (k * dt) := by grind
          rw [this]
          have : dec * (k * dt) ≤ 1 * (k * dt) := Rat.mul_le_mul_of_nonneg_right hdec (Rat.le_of_lt hkdt)
          grind
      · grind

/-- The decrease branch lands on the target whenever `dec·CFL ≤ target`. That holds for every CFL in
the branch when `dec·CFL_hi ≤ target`. -/
theorem decrease_never_binds (dt c tgt dec hi : Rat) (hdt : 0 < dt) (hc : 0 < c) (hchi : c < hi)
    (hdec : 0 ≤ dec) (hcond : dec * hi ≤ tgt) :
    maxR (dt * tgt / c) (dt * dec) = dt * tgt / c := by
  unfold maxR
  have hc0 : c ≠ 0 := by grind
  have hdc : dec * c ≤ dec * hi := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hchi) hdec
  have e : dt * tgt / c - dt * dec = dt * (tgt - dec * c) / c := by grind
  have : 0 ≤ dt * (tgt - dec * c) / c := div_nonneg' (Rat.mul_nonneg (Rat.le_of_lt hdt) (by grind)) hc
  have : dt * tgt / c ≥ dt * dec := by grind
  rw [if_pos this]

/-- The increase branch is capped by `inc` whenever `inc·CFL < target`; that holds for every CFL in
the branch when `inc·CFL_lo ≤ target`. -/
theorem increase_always_binds (dt c tgt inc lo : Rat) (hdt : 0 < dt) (hc : 0 < c) (hclo : c < lo)
    (hinc : 0 < inc) (hcond : inc * lo ≤ tgt) :
    minR (dt * tgt / c) (dt * inc) = dt * inc := by
  unfold minR
  have hc0 : c ≠ 0 := by grind
  have hic : inc * c < inc * lo := Rat.mul_lt_mul_of_pos_left hclo hinc
  have e : dt * tgt / c - dt * inc = dt * (tgt - inc * c) / c := by grind
  have : 0 < dt * (tgt - inc * c) / c := div_pos' (Rat.mul_pos hdt (by grind)) hc
  have : ¬ (dt * tgt / c ≤ dt * inc) := by grind
  rw [if_neg this]

/-- The defaults meet both conditions: `0.8 · 0.6 = 0.48 ≤ 0.5` and `1.2 · 0.4 = 0.48 ≤ 0.5`. So with
the defaults the decrease factor never limits the step, and every increase is exactly ×1.2. -/
theorem defaults_meet_conditions : (4/5 : Rat) * (3/5) ≤ 1/2 ∧ (6/5 : Rat) * (2/5) ≤ 1/2 := by
  constructor <;> decide +kernel

/-! ## `tl_roundoff_DT` (timeloop.f90 2133-2170), applied when 3 or more steps are needed -/

def roundDT (dt : Rat) : Rat :=
  if dt > 5 then (dt.floor : Rat)
  else if dt > 1 then ((dt * 10).floor : Rat) / 10
  else if dt > 1/10 then ((dt * 100).floor : Rat) / 100
  else dt

theorem div_le_of_le_mul {f x c : Rat} (hc : 0 < c) (h : f ≤ x * c) : f / c ≤ x := by
  have hc0 : c ≠ 0 := by grind
  have hi : 0 ≤ c⁻¹ := Rat.le_of_lt (by have := div_pos' (by decide : (0:Rat) < 1) hc; rw [Rat.div_def] at this; grind)
  have := Rat.mul_le_mul_of_nonneg_right h hi
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c hc0, Rat.mul_one] at this
  rw [Rat.div_def]; exact this

theorem lt_div_of_mul_lt {f x c : Rat} (hc : 0 < c) (h : x * c < f) : x < f / c := by
  have hc0 : c ≠ 0 := by grind
  have hi : 0 < c⁻¹ := by have := div_pos' (by decide : (0:Rat) < 1) hc; rw [Rat.div_def] at this; grind
  have := Rat.mul_lt_mul_of_pos_right h hi
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c hc0, Rat.mul_one] at this
  rw [Rat.div_def]; exact this

theorem div_lt_of_lt_mul {f x c : Rat} (hc : 0 < c) (h : f < x * c) : f / c < x := by
  have hc0 : c ≠ 0 := by grind
  have hi : 0 < c⁻¹ := by have := div_pos' (by decide : (0:Rat) < 1) hc; rw [Rat.div_def] at this; grind
  have := Rat.mul_lt_mul_of_pos_right h hi
  rw [Rat.mul_assoc, Rat.mul_inv_cancel c hc0, Rat.mul_one] at this
  rw [Rat.div_def]; exact this

theorem roundDT_le (dt : Rat) : roundDT dt ≤ dt := by
  unfold roundDT
  have a := Rat.floor_le dt
  have b := Rat.floor_le (dt * 10)
  have c := Rat.floor_le (dt * 100)
  by_cases h1 : dt > 5
  · rw [if_pos h1]; exact a
  · rw [if_neg h1]
    by_cases h2 : dt > 1
    · rw [if_pos h2]; exact div_le_of_le_mul (by decide) b
    · rw [if_neg h2]
      split
      · exact div_le_of_le_mul (by decide) c
      · exact Rat.le_refl

/-- Rounding keeps more than 4/5 of any step above 0.1 s (stated as `5·round > 4·dt`). -/
theorem roundDT_gt (dt : Rat) (h : 1 < 10 * dt) : 5 * roundDT dt > 4 * dt := by
  unfold roundDT
  have a := Rat.lt_floor_add_one dt
  have b := Rat.lt_floor_add_one (dt * 10)
  have c := Rat.lt_floor_add_one (dt * 100)
  push_cast at a b c
  by_cases h1 : dt > 5
  · rw [if_pos h1]; grind
  · rw [if_neg h1]
    by_cases h2 : dt > 1
    · rw [if_pos h2]
      -- floor(10 dt) > 10 dt - 1 ≥ 8 dt, so floor/10 > 8dt/10
      have : (dt * 8) * 10 < ((dt * 10).floor : Rat) * 10 := by grind
      have k : dt * 8 < ((dt * 10).floor : Rat) := by grind
      have := lt_div_of_mul_lt (c := 10) (by decide) (show (dt * 8 / 10) * 10 < ((dt * 10).floor : Rat) by
        rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (10 : Rat)⁻¹ 10, Rat.mul_inv_cancel 10 (by decide), Rat.mul_one]; exact k)
      have e : dt * 8 / 10 * 5 = 4 * dt := by rw [Rat.div_def]; grind
      grind
    · rw [if_neg h2]
      have h3 : dt > 1/10 := div_lt_of_lt_mul (c := 10) (by decide) (by grind)
      rw [if_pos h3]
      have k : dt * 80 < ((dt * 100).floor : Rat) := by grind
      have := lt_div_of_mul_lt (c := 100) (by decide) (show (dt * 80 / 100) * 100 < ((dt * 100).floor : Rat) by
        rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (100 : Rat)⁻¹ 100, Rat.mul_inv_cancel 100 (by decide), Rat.mul_one]; exact k)
      have e : dt * 80 / 100 * 5 = 4 * dt := by rw [Rat.div_def]; grind
      grind

/-- The comment says "two decimal places"; the code keeps one. 5.99 s loses 16.5%. -/
theorem roundDT_one_decimal : roundDT (123/100) = 6/5 ∧ roundDT (599/100) = 5 := by
  unfold roundDT; constructor <;> decide +kernel

/-! ## `bc_interpolate_timeseries` (boundary_conditions.f90 647-705) -/

/-- The routine as coded, for a head BC: the second exact-match test reads the time from the
flow table (`tuFlow`) instead of the head table. -/
def bcInterpCode (tl tu tuFlow vl vu t : Rat) : Rat :=
  if vl = vu then vl
  else if tl = t then vl
  else if tuFlow = t then vu
  else vl + (t - tl) * (vu - vl) / (tu - tl)

def bcInterpTrue (tl tu vl vu t : Rat) : Rat :=
  if vl = vu then vl
  else if tl = t then vl
  else if tu = t then vu
  else vl + (t - tl) * (vu - vl) / (tu - tl)

/-- Stage 9.8 m at 0 s and 10.6 m at 3600 s; a flow series with a point at 1800 s.
At 1800 s the code returns 10.6 m; the interpolated stage is 10.2 m. -/
theorem head_interp_uses_flow_table :
    bcInterpCode 0 3600 1800 (49/5) (53/5) 1800 = 53/5 ∧
    bcInterpTrue 0 3600 (49/5) (53/5) 1800 = 51/5 := by
  unfold bcInterpCode bcInterpTrue; constructor <;> decide +kernel

/-! ## Negative inflow clamp (boundary_conditions.f90 525-529) -/

def clampInflow (q : Rat) : Rat := absR (maxR q 0)

theorem negative_check_dead (q : Rat) : ¬ (clampInflow q < 0) := by
  unfold clampInflow absR maxR
  by_cases h : q ≥ 0
  · rw [if_pos h]; by_cases h' : q < 0
    · grind
    · rw [if_neg h']; grind
  · rw [if_neg h]; grind

theorem negative_inflow_clipped (q : Rat) (h : q < 0) : clampInflow q = 0 := by
  unfold clampInflow absR maxR
  have : ¬ q ≥ 0 := by grind
  rw [if_neg this]; grind

/-! ## `tl_limit_BChead_inflow_dt` (timeloop.f90 1605-1668)

Each head BC is `(Qface, limit)`, `limit` being the step its inflow allows (already `≥ dt` when
its depth is large). The code leaves the loop at the first BC with `Qface ≥ 0`. -/

def limitExit : List (Rat × Rat) → Rat → Rat
  | [], dt => dt
  | (q, l) :: rest, dt => if q ≥ 0 then dt else limitExit rest (minR l dt)

def limitCycle : List (Rat × Rat) → Rat → Rat
  | [], dt => dt
  | (q, l) :: rest, dt => if q ≥ 0 then limitCycle rest dt else limitCycle rest (minR l dt)

theorem limitCycle_le (xs : List (Rat × Rat)) : ∀ dt, limitCycle xs dt ≤ dt := by
  induction xs with
  | nil => intro dt; simp [limitCycle]; exact Rat.le_refl
  | cons x rest ih =>
    intro dt; obtain ⟨q, l⟩ := x
    simp only [limitCycle]
    split
    · exact ih dt
    · have := ih (minR l dt); unfold minR at *; split <;> grind

theorem limitCycle_mono (xs : List (Rat × Rat)) : ∀ a b, a ≤ b → limitCycle xs a ≤ limitCycle xs b := by
  induction xs with
  | nil => intro a b h; simpa [limitCycle] using h
  | cons x rest ih =>
    intro a b h; obtain ⟨q, l⟩ := x
    simp only [limitCycle]
    split
    · exact ih a b h
    · apply ih; unfold minR; split <;> split <;> grind

/-- Visiting every head BC never gives a larger step than exiting early. -/
theorem limiter_exit_le (xs : List (Rat × Rat)) : ∀ dt, limitCycle xs dt ≤ limitExit xs dt := by
  induction xs with
  | nil => intro dt; simp [limitCycle, limitExit]; exact Rat.le_refl
  | cons x rest ih =>
    intro dt; obtain ⟨q, l⟩ := x
    simp only [limitCycle, limitExit]
    split
    · exact limitCycle_le rest dt
    · exact ih _

/-- Outfall 1 drains, outfall 2 flows back in and would limit the step to 5 s: the code keeps 60 s. -/
theorem limiter_exit_example :
    limitExit [(1/1000, 60), (-2/1000, 5)] 60 = 60 ∧ limitCycle [(1/1000, 60), (-2/1000, 5)] 60 = 5 := by
  constructor <;> decide +kernel

/-! ## Dry-weather pattern factor (`api.c` api_get_flowBC 398-438 vs EPA `inflow_getDwfInflow`)

Pattern indices are 0-based; `-1` means none. -/

def dwfFactorCode (hIdx wIdx : Int) (hf wf : Rat) (weekend : Bool) : Rat :=
  (if hIdx > 0 then hf else 1) * (if wIdx > 0 ∧ weekend = true then wf else 1)

def dwfFactorEPA (hIdx wIdx : Int) (hf wf : Rat) (weekend : Bool) : Rat :=
  if wIdx ≥ 0 then (if weekend = true then wf else if hIdx ≥ 0 then hf else 1)
  else if hIdx ≥ 0 then hf else 1

/-- An hourly pattern that is the first pattern in the file (index 0) is ignored. -/
theorem dwf_pattern_zero_ignored (hf : Rat) :
    dwfFactorCode 0 (-1) hf 1 false = 1 ∧ dwfFactorEPA 0 (-1) hf 1 false = hf := by
  unfold dwfFactorCode dwfFactorEPA; constructor <;> grind

/-- On a weekend with both patterns, EPA uses the weekend factor in place of the hourly one;
SWMM5+ multiplies them. -/
theorem dwf_weekend_double (hf wf : Rat) :
    dwfFactorCode 1 2 hf wf true = hf * wf ∧ dwfFactorEPA 1 2 hf wf true = wf := by
  unfold dwfFactorCode dwfFactorEPA; constructor <;> grind

/-- Weekdays with positive indices agree. -/
theorem dwf_weekday_agree (h w : Int) (hf wf : Rat) (hh : 0 < h) (hw : 0 < w) :
    dwfFactorCode h w hf wf false = dwfFactorEPA h w hf wf false := by
  unfold dwfFactorCode dwfFactorEPA; split <;> split <;> grind

/-! ## Flow BC re-fetch (finding 15)

The engine's re-fetched table was `10800, 3600, 7200, 10800` s (diagnostic print), because the next
pattern time is taken from an uninitialised `new_inflow_time` (≈ 0). -/

def intervals : List Rat → List Rat
  | a :: b :: rest => (b - a) :: intervals (b :: rest)
  | _ => []

theorem refetch_negative_interval :
    intervals [10800, 3600, 7200, 10800] = [-7200, 3600, 3600] ∧
    minR (-7200) 1 < 0 := by
  constructor <;> decide +kernel

end Swmm5Plus
