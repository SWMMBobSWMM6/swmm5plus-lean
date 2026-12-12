import Swmm5Plus.Defs
/-!
# Finding: the dry-element block in `update_interpweights_CC` writes `w_dQ` twice and `w_dH` never,
# and its geometry and head assignments are overwritten a few lines later

update.f90 607-626, in order:
```fortran
where (elemR(thisP,er_Depth) .le. setting%ZeroValue%Depth)     ! 607
    w_uQ(thisP) = setting%Limiter%InterpWeight%Maximum             ! 608
    w_dQ(thisP) = setting%Limiter%InterpWeight%Maximum             ! 609
    w_uG(thisP) = setting%Limiter%InterpWeight%Maximum             ! 610
    w_dG(thisP) = setting%Limiter%InterpWeight%Maximum             ! 611
    w_uH(thisP) = setting%Limiter%InterpWeight%Maximum             ! 612
    w_dQ(thisP) = setting%Limiter%InterpWeight%Maximum             ! 613  <- w_dQ again; w_dH never
endwhere
w_uG(thisP) = w_uQ(thisP)                                          ! 618
w_dG(thisP) = w_dQ(thisP)                                          ! 619
w_uP(thisP) = w_uQ(thisP)                                          ! 620
w_dP(thisP) = w_dQ(thisP)                                          ! 621
w_uH(thisP) = onehalfR * length(thisP)                             ! 625
w_dH(thisP) = onehalfR * length(thisP)                             ! 626
```
The theorems below run those twelve assignments on a record of the eight weights. They show
that only lines 608-609 survive (`dry_block_only_Q_matters`), and that a dry element ends
with length-scaled head weights `L/2`, not `Maximum` (`dry_head_weights`). The junction-branch
routine treats a dry branch differently: it sets all six weights to `Maximum` and skips the rest
(update.f90 303-311, the `cycle`), so its head weights do stay at `Maximum`.

Whether the CC behaviour is intended cannot be read from the code. The comment at 623-624 says
"head uses length scale interpolation. This shouldn't need limiters", which fits the overwrite,
but then lines 610-613 do nothing, and line 613 looks like a typo for `w_dH`.
-/
namespace Swmm5Plus

structure Weights where
  uQ : Rat
  dQ : Rat
  uG : Rat
  dG : Rat
  uH : Rat
  dH : Rat
  uP : Rat
  dP : Rat

/-- update.f90 607-614, as written. -/
def dryBlock (dry : Bool) (wMax : Rat) (w : Weights) : Weights :=
  if dry then
    let w := { w with uQ := wMax }   -- 608
    let w := { w with dQ := wMax }   -- 609
    let w := { w with uG := wMax }   -- 610
    let w := { w with dG := wMax }   -- 611
    let w := { w with uH := wMax }   -- 612
    let w := { w with dQ := wMax }   -- 613
    w
  else w

/-- The same block with only the flowrate lines 608-609. -/
def dryBlockQ (dry : Bool) (wMax : Rat) (w : Weights) : Weights :=
  if dry then { w with uQ := wMax, dQ := wMax } else w

/-- update.f90 618-626. -/
def tailCopies (L : Rat) (w : Weights) : Weights :=
  let w := { w with uG := w.uQ }        -- 618
  let w := { w with dG := w.dQ }        -- 619
  let w := { w with uP := w.uQ }        -- 620
  let w := { w with dP := w.dQ }        -- 621
  let w := { w with uH := (1/2) * L }   -- 625
  let w := { w with dH := (1/2) * L }   -- 626
  w

/-- Lines 610-613 are dead: dropping them changes no weight. -/
theorem dry_block_only_Q_matters (dry : Bool) (wMax L : Rat) (w : Weights) :
    tailCopies L (dryBlock dry wMax w) = tailCopies L (dryBlockQ dry wMax w) := by
  cases dry <;> rfl

/-- The block never touches `w_dH`. -/
theorem dry_block_skips_dH (dry : Bool) (wMax : Rat) (w : Weights) :
    (dryBlock dry wMax w).dH = w.dH := by
  cases dry <;> rfl

/-- A dry CC element ends with head weights `L/2` on both sides, whatever the block set. -/
theorem dry_head_weights (wMax L : Rat) (w : Weights) :
    (tailCopies L (dryBlock true wMax w)).uH = (1/2) * L ∧
    (tailCopies L (dryBlock true wMax w)).dH = (1/2) * L := by
  exact ⟨rfl, rfl⟩

/-- …while its flowrate, geometry and Preissmann weights are all `Maximum`. -/
theorem dry_QGP_weights (wMax L : Rat) (w : Weights) :
    let r := tailCopies L (dryBlock true wMax w)
    r.uQ = wMax ∧ r.dQ = wMax ∧ r.uG = wMax ∧ r.dG = wMax ∧ r.uP = wMax ∧ r.dP = wMax := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Swmm5Plus
