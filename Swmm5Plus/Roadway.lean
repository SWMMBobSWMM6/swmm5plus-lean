/-!
# Finding: the roadway weir looks up its coefficients with the wrong variables and keeps flowing when dry

`roadway_weir_elements.f90` is a port of EPA SWMM's `roadway.c` (FHWA HDS-5 roadway overtopping).
Three differences from the original, all about which number goes into which table:

```fortran
hOverL = HeadUp / RoadWidth
if  (hOverL .le. 0.15) then
    if (RoadSurface == Paved) then
        disCoeff = get_table_val(hOverL, Cd_LowPaved, N_Cd_LowPaved)
...
if (HeadDn > zeroR) then
    dnHoverL = HeadDn / RoadWidth
    if (RoadSurface == Paved) then
        subFactor = get_table_val(dnHoverL, Sf_Paved, N_Sf_Paved)
```
EPA `roadway.c` `getCd`: the low-head table is read at the head `hWr` itself, and the submergence
table at `htH = ht / hWr` (downstream over upstream head):
```c
if ( roadSurf == PAVED ) cR = getY(hWr, Cr_Low_Paved, N_Cr_Low_Paved);
...
htH = ht / hWr;
if ( roadSurf == PAVED ) kT = getY(htH, Kt_Paved, N_Kt_Paved);
```
* `submergence_ignored`: the submergence table starts at 0.8, so SWMM5+ applies no submergence at all
  until the downstream head reaches 80% of the road WIDTH. Example: a 10 m road, 0.50 m over the
  crown upstream and 0.49 m downstream: EPA's factor is 0.60, SWMM5+'s is 1.00, so the flow is 67% high.
* `low_table_wrong_axis`: the low-head table's x axis is head in feet (0 to 4). SWMM5+ reads it at
  `h/L ≤ 0.15`, so it only ever uses the first sliver of the table.
* `stale_flow_when_dry`: `roadway_weir_flow` sets `Flowrate` only inside `if (HeadUp > zeroR)`, and
  `weir_compute` does not reset it, so when the water drops below the road the weir keeps its last
  flow. EPA returns 0 in that case.
-/
namespace Swmm5Plus

/-- `get_table_val` (roadway_weir_elements.f90 185-213): clamp, then linear interpolation. -/
def tableVal : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | [(_, y)], _ => y
  | (x0, y0) :: (x1, y1) :: rest, x =>
    if x ≤ x0 then y0
    else if x ≤ x1 then y0 + (x - x0) * (y1 - y0) / (x1 - x0)
    else tableVal ((x1, y1) :: rest) x

/-- `Sf_Paved` as reshaped (column 1 = ratio, column 2 = factor), same values as EPA `Kt_Paved`. -/
def sfPaved : List (Rat × Rat) :=
  [(4/5, 1), (17/20, 49/50), (9/10, 23/25), (93/100, 17/20), (19/20, 4/5),
   (97/100, 7/10), (49/50, 3/5), (99/100, 1/2), (1, 2/5)]

theorem submergence_ignored :
    tableVal sfPaved ((49/100) / 10) = 1 ∧ tableVal sfPaved ((49/100) / (1/2)) = 3/5 := by
  constructor <;> decide +kernel

/-- `Cd_LowPaved` x axis (head, ft): 0, 0.2, 0.7, 4.0. With `h/L ≤ 0.15` the lookup never gets past
the first segment, whatever the head. -/
theorem low_table_wrong_axis (hOverL : Rat) (h : hOverL ≤ 3/20) :
    hOverL ≤ (1/5 : Rat) := by grind

/-- One call of `roadway_weir_flow` on the stored flowrate. -/
def roadwayStep (headUp newQ oldQ : Rat) : Rat := if headUp > 0 then newQ else oldQ

theorem stale_flow_when_dry (headUp newQ oldQ : Rat) (h : headUp ≤ 0) :
    roadwayStep headUp newQ oldQ = oldQ := by
  unfold roadwayStep; rw [if_neg (by grind)]

end Swmm5Plus
