import Swmm5Plus.Defs
/-!
# Cross-section table lookup (`xsect_tables.f90`)

SWMM5+ looks up normalised geometry in uniform tables of `nItems` entries, spacing
`δ = 1/(nItems − 1)`. The position is `int(x/δ) + 1`. Inside a cell it interpolates linearly, and
in the first two cells it adds a three-point quadratic correction (the EPA SWMM `lookup`
algorithm, xsect.c), clipped at zero:
```fortran
outvalue = table(position) + (normalizedInput - real((position - oneI),8) * delta) &
                 *(table(position+oneI) - table(position)) / delta
...
if ((position .GT. zeroI) .and. (position .LE. twoI)) then
    outvalue = max(zeroR, outvalue + ( (normalizedInput - real((position - oneI),8)*delta) &
                   *(normalizedInput - real((position),8)*delta) / (delta * delta) ) &
             *( onehalfR * table(position) - table(position + oneI) + onehalfR * table(position + twoI) ) )
```
* `lin_mono`: the linear part is monotone inside a cell whenever the table is non-decreasing there.
* `quad_lookup_dips`: the quadratic correction is NOT monotone in general. For the non-decreasing
  table `0, 1, 1, 5`, the lookup halfway through the second cell returns 0.5, below the 1 at the
  start of that cell. Smooth built-in shapes (circle, egg, …) do not do this. An irregular transect
  with a flat bench and then a steep bank in its lowest few percent can. Inherited from EPA SWMM.
* **Finding (off by one).** `xsect_table_lookup_array` (irregular transects) clamps with `.GT.`:
  ```fortran
  position(thisP) = int(normalizedInput(thisP) / delta) +oneI
  where (position(thisP) .LT. oneI)
      position(thisP) = oneI ; normalizedInput(thisP) = zeroR
  elsewhere (position(thisP) .GT. nItems)
      position(thisP) = nItems-1 ; normalizedInput(thisP) = oneR
  endwhere
  ... table(tidx(kk),position(kk) + oneI) ...
  ```
  `position_at_full`, `position_window`: for every input from exactly 1 up to `1 + δ` the position is
  `nItems`, which passes the clamp, and the interpolation reads `table(·, nItems + 1)`, one past the
  end of the table. The singular and pure-array versions use `.GE. nItems` and are safe.
  `gfortran -fcheck=bounds` on the copied lines stops with an out-of-bounds read
  (`engine/probe5_output.txt`).
-/
namespace Swmm5Plus

/-- Linear part inside cell `p` (1-based), xsect_tables.f90 381-383. -/
def linPart (tp tp1 x δ : Rat) (p : Int) : Rat := tp + (x - ((p - 1 : Int) : Rat) * δ) * (tp1 - tp) / δ

theorem lin_mono (tp tp1 x1 x2 δ : Rat) (p : Int) (hδ : 0 < δ) (ht : tp ≤ tp1) (h : x1 ≤ x2) :
    linPart tp tp1 x1 δ p ≤ linPart tp tp1 x2 δ p := by
  unfold linPart
  have e : (x2 - ((p - 1 : Int) : Rat) * δ) * (tp1 - tp) / δ - (x1 - ((p - 1 : Int) : Rat) * δ) * (tp1 - tp) / δ
         = (x2 - x1) * (tp1 - tp) / δ := by grind
  have : 0 ≤ (x2 - x1) * (tp1 - tp) / δ := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (Rat.le_of_lt (Rat.inv_pos.mpr hδ))
  grind

/-- The full lookup in a low cell (`p ≤ 2`), with the quadratic correction and the `max(0, ·)`. -/
def quadLookup (tp tp1 tp2 x δ : Rat) (p : Int) : Rat :=
  maxR 0 (linPart tp tp1 x δ p
    + ((x - ((p - 1 : Int) : Rat) * δ) * (x - (p : Rat) * δ) / (δ * δ))
      * ((1/2) * tp - tp1 + (1/2) * tp2))

/-- Table `0, 1, 1, 5` at spacing `δ = 1/50`. Cell 2 starts at `x = 1/50` with value 1; halfway
through it (`x = 3/100`) the lookup gives 1/2. Non-decreasing table, decreasing lookup. -/
theorem quad_lookup_dips :
    quadLookup 1 1 5 (1/50) (1/50) 2 = 1 ∧ quadLookup 1 1 5 (3/100) (1/50) 2 = 1/2 := by
  unfold quadLookup linPart maxR; constructor <;> decide +kernel

/-- `int(x/δ) + 1` for non-negative `x` (Fortran `int` truncates toward zero, which is the floor
here). -/
def tablePos (x δ : Rat) : Int := (x / δ).floor + 1

/-- A 51-entry table (`δ = 1/50`) at exactly full: position 51 = `nItems`, which the `.GT.`
clamp lets through, so the interpolation reads entry 52. -/
theorem position_at_full : tablePos 1 (1/50) = 51 ∧ ¬ (tablePos 1 (1/50) > 51) := by
  unfold tablePos; constructor <;> decide +kernel

/-- …and the same for every input in `[1, 1 + δ)`. -/
theorem position_window (x : Rat) (h1 : 1 ≤ x) (h2 : x < 1 + 1/50) : tablePos x (1/50) = 51 := by
  unfold tablePos
  have a := Rat.floor_le (x / (1/50))
  have b := Rat.lt_floor_add_one (x / (1/50))
  have e : x / (1/50) = 50 * x := by grind
  rw [e] at a b ⊢
  generalize hk : (50 * x).floor = k at a b
  have c1 : (k : Rat) < 51 := by grind
  have c2 : (50 : Rat) < ((k + 1 : Int) : Rat) := by grind
  have d1 : k < 51 := by exact_mod_cast c1
  have d2 : 50 < k + 1 := by exact_mod_cast c2
  omega

/-- With the `.GE.` clamp of the other two versions, no input reaches index `nItems + 1`. -/
theorem ge_clamp_safe (pos nItems : Int) (h : 2 ≤ nItems) :
    let pos' := if pos < 1 then 1 else if pos ≥ nItems then nItems - 1 else pos
    1 ≤ pos' ∧ pos' + 1 ≤ nItems := by
  intro pos'; simp only [pos']; split <;> (try split) <;> omega

end Swmm5Plus
