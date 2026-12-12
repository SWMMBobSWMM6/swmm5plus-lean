/-!
# SWMM5+ time-step kernels, transcribed over exact rationals

Source: CIMM-ORG/SWMM5plus-1, commit `afd44de` (2024-11-25), the public-domain Beta.
Every definition below is one Fortran statement (or one `where` block) copied term for
term. The file and line are given on each. Arrays become scalars: each Fortran line acts
element by element on a pack `thisP`, so the scalar form is the whole story.

Two differences from Fortran `real(8)` matter and are stated wherever they bite:
* Lean's `Rat` is exact, so these are statements about the algorithm, not about rounding.
* Lean defines `x / 0 = 0`. IEEE 754 gives `±Inf` or `NaN`. No theorem here depends on a
  division by zero; where the Fortran can divide by zero, a theorem says so explicitly.

`|x|` is written `absR x` (core Lean has no `abs` on `Rat` without Mathlib).
-/
namespace Swmm5Plus

/-- `abs(x)` -/
def absR (x : Rat) : Rat := if x < 0 then -x else x

/-- `min(a,b)` and `max(a,b)` as Fortran intrinsics on ordinary (non-NaN) values. -/
def minR (a b : Rat) : Rat := if a ≤ b then a else b
def maxR (a b : Rat) : Rat := if a ≥ b then a else b

/-! ## Face interpolation — `face.f90` 1502-1506 (`face_interp_interior_set`)

```fortran
faceR(thisP,fset(ii)) = &
    (+elemR(eup(thisP),eset(ii)) * elemR(edn(thisP),eWup) &
     +elemR(edn(thisP),eset(ii)) * elemR(eup(thisP),eWdn) &
    ) / &
    ( elemR(edn(thisP),eWup) + elemR(eup(thisP),eWdn))
```
`vUp`, `vDn`: the element values on either side of the face.
`wB` = `elemR(edn,eWup)`: the *upstream* weight of the *downstream* element.
`wA` = `elemR(eup,eWdn)`: the *downstream* weight of the *upstream* element. -/
def faceInterp (vUp vDn wB wA : Rat) : Rat :=
  (vUp * wB + vDn * wA) / (wB + wA)

/-! ## Interpolation weights for CC elements — `update.f90` 552-604 (`update_interpweights_CC`)

The weights are time scales: half the element length divided by a characteristic speed. -/

/-- `invSpeedDif`, update.f90 563, 568-572:
```fortran
invSpeedDif(thisP) = velocity(thisP) - invSpeedDif(thisP)      ! v - c
where (abs(invSpeedDif(thisP)) > epsilon)
    invSpeedDif(thisP) = oneR / invSpeedDif(thisP)
elsewhere
    invSpeedDif(thisP) = -setting%Limiter%InterpWeight%Maximum / (onehalfR * length(thisP))
endwhere
``` -/
def invSpeedDif (eps wMax L v c : Rat) : Rat :=
  if absR (v - c) > eps then 1 / (v - c) else -wMax / ((1/2) * L)

/-- `invSpeedSum`, update.f90 564, 574-578 (same pattern with `v + c` and `+Maximum`). -/
def invSpeedSum (eps wMax L v c : Rat) : Rat :=
  if absR (v + c) > eps then 1 / (v + c) else wMax / ((1/2) * L)

/-- The three limiter `where` blocks, update.f90 585-593 (and 596-604 for `w_dQ`):
```fortran
where (w_uQ(thisP) < zeroR)              ; w_uQ = Maximum ; endwhere   ! supercritical
where (w_uQ(thisP) < ...%Minimum)        ; w_uQ = Minimum ; endwhere
where (w_uQ(thisP) > ...%Maximum)        ; w_uQ = Maximum ; endwhere
``` -/
def limitW (wMin wMax w : Rat) : Rat :=
  let w1 := if w < 0 then wMax else w
  let w2 := if w1 < wMin then wMin else w1
  if w2 > wMax then wMax else w2

/-- `w_uQ`, update.f90 580 then 585-593. -/
def wUQ (eps wMin wMax L v c : Rat) : Rat :=
  limitW wMin wMax (-(1/2) * L * invSpeedDif eps wMax L v c)

/-- `w_dQ`, update.f90 581 then 596-604. -/
def wDQ (eps wMin wMax L v c : Rat) : Rat :=
  limitW wMin wMax ((1/2) * L * invSpeedSum eps wMax L v c)

/-! ## Continuity — `rk2_lowlevel.f90` -/

/-- Net flowrate of a channel/conduit element, rk2_lowlevel.f90 63:
`elemR(thisP,outCol) = fQ(iup(thisP)) - fQ(idn(thisP)) + eQlat(thisP)` -/
def netQ (qUp qDn qLat : Rat) : Rat := qUp - qDn + qLat

/-- Volume update, rk2_lowlevel.f90 92:
`elemR(thisP,outCol) = VolumeN0(thisP) + crk(istep) * dt * Csource(thisP)` -/
def volStep (crk dt V0 S : Rat) : Rat := V0 + crk * dt * S

/-- `crk2 = [0.5d0, 1.0d0]`, define_settings.f90 671 ("NOT A USER SETTING"). -/
def crk1 : Rat := 1/2
def crk2 : Rat := 1

/-! ## Momentum — `rk2_lowlevel.f90` -/

/-- Semi-implicit momentum solve, rk2_lowlevel.f90 461-463:
```fortran
elemR(thisP,outCol) =  &
        ( volumeLast(thisP) * velocityLast(thisP) + crk(istep) * delt * Msource(thisP) ) &
        / ( oneR + crk(istep) * delt * GammaM(thisP) )
```
The result is the momentum `V*u = Q*L` at the new stage. -/
def momSolve (V0 u0 crk dt S gam : Rat) : Rat :=
  (V0 * u0 + crk * dt * S) / (1 + crk * dt * gam)

/-- Manning friction coefficient, rk2_lowlevel.f90 321-324 (same-sign branch):
`grav * (mn**2) * abs(velocity) / (rh**fourthirds)`. `R43` stands for `rh**(4/3)`,
which is positive whenever `rh > 0`; it is kept abstract because `Rat` has no real powers. -/
def gammaCM (g n v R43 : Rat) : Rat := g * (n * n) * absR v / R43

/-- Manning, flow-reversal branch, rk2_lowlevel.f90 333-336:
`grav * ((ReversalFactor*mn)**2) * onehalf * (abs(velocity) + abs(velocityOld)) / rh**(4/3)` -/
def gammaCMrev (g n rf v vOld R43 : Rat) : Rat :=
  g * ((rf * n) * (rf * n)) * (1/2) * (absR v + absR vOld) / R43

/-- Darcy-Weisbach force main, rk2_lowlevel.f90 382-384:
`(DWf * abs(velocity)) / (eightR * Afull/Pfull)` -/
def gammaDW (f v Af Pf : Rat) : Rat := (f * absR v) / (8 * Af / Pf)

/-- Minor loss added to gamma, rk2_lowlevel.f90 425-429:
`elemR(thisP,inoutCol) + abs(velocity) * Kconduit / (twoR * length)` -/
def gammaML (gam0 v K L : Rat) : Rat := gam0 + absR v * K / (2 * L)

/-! ## Preissmann slot — `preissmann_slot.f90` -/

/-- Static slot width, preissmann_slot.f90 559: `(grav * fullarea) / (PCelerity ** twoR)` -/
def slotWidthStatic (g Af c : Rat) : Rat := (g * Af) / (c * c)

/-- Slot area, preissmann_slot.f90 552-553: `max(volume - fullVolume, 0) / length` -/
def slotArea (V Vfull L : Rat) : Rat := maxR (V - Vfull) 0 / L

/-- Preissmann celerity, preissmann_slot.f90 558 / 590: `min(TargetPCelerity / PNumber, TargetPCelerity)` -/
def pCelerity (cT P : Rat) : Rat := minR (cT / P) cT

/-- Dynamic slot (the default `Method = DynamicSlot`, define_settings.f90 224),
preissmann_slot.f90 605: `dSlotDepth = (dSlotArea * (PCelerity ** twoI)) / (grav * fullArea)` -/
def dSlotDepth (dA c g Af : Rat) : Rat := (dA * (c * c)) / (g * Af)

/-- preissmann_slot.f90 607: `SlotWidth = dSlotArea / dSlotDepth` -/
def slotWidthDynamic (dA c g Af : Rat) : Rat := dA / dSlotDepth dA c g Af

end Swmm5Plus
