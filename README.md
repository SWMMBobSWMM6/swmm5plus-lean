# Swmm5Plus — the SWMM5+ time-step kernels checked in Lean 4

**One sentence:** 206 machine-checked theorems about the SWMM5+ time step, its cross-section geometry, storage units and irregular channels, culverts, pumps, air pockets, initial conditions, its boundary conditions and its time-step control, from face interpolation through the junction solver, weirs, orifices, outlets, jumps and geometry to the engine's own whole-step mass balance. Most confirm that the numerics do what they claim. Twenty-two findings are code defects. Fifteen of them (3, 4, 5, 10–19, 21, 22) have been seen in full SWMM5+ runs, after building SWMM5+ with gfortran (`engine-run/`).

The running findings document is `docs/SWMM5plus-Lean-Findings.docx`. It is rebuilt from `docs/findings.json` by `docs/build_findings_docx.js` after every stage.

**Stage 10** covers the written parts of culverts and pumps, which cannot run to the end in this commit (finding 9). No new defects: the inlet-control formulas invert the FHWA relations, the submergence head is the FHWA `Ku·Q/(A·√D) = 4` boundary, the transition blend is continuous, and the 57-row coefficient table matches EPA SWMM 5.1.13's `culvert.c` exactly (`engine-run/checks/check_culvert_table.py`).

**Stage 9** covers air entrapment and the initial conditions, and found no new code defects. The air-pocket pressure step moves the head the right way and agrees with the polytropic law to first order; the vent flow chokes at the κ = 1.4 ratio although the default exponent is 1.2 (under 0.4%, observation O9). Initial heads stay between the end-node heads, and the depth–volume correction is exact in one step for constant width.

**Stage 8** covers storage units and irregular channels. Functional storage inverts its volume exactly for exponents 0 and 1 when the coefficient is positive, and tabular storage integrates its area table as EPA does. Two new findings, both seen in runs: a constant-area functional storage written with exponent 1 divides 0 by 0 and reports itself full from the first step (21); and irregular channels look the hydraulic radius up in the top-width table, which makes it 2.8 times too large at an eighth of full depth, and set the overfull top width to a depth (22).

**Stage 7** covers the boundary conditions and the time-step control. The CFL controller is sound: with velocities held for the step, it never sets a step whose CFL exceeds `CFL_hi`, and with the defaults the decrease factor never binds and every increase is exactly ×1.2; rounding only shortens the step, by less than 1/5. Six new findings. The worst (15): when an inflow table with a pattern is re-fetched (after 1000 entries by default, about 42 days of an hourly dry-weather pattern), an uninitialised time sends the pattern clock back to the start, the BC table runs backwards, and the run stops with a message blaming excessive head; one line fixes it. Also: head BCs test times in the flow table (16, out of bounds under `-fcheck=bounds`), the inflow-BC dt limiter mixes array shapes (17), the head-BC limiter exits at the first draining outfall (18), the first dry-weather pattern in a file is ignored and weekends double-count (19), and a settings key writes the wrong variable (20).

**Stage 6** covers the cross-section geometry (`geometry_lowlevel.f90` and the shape files), which every element runs on every step. The open channels are consistent: depth from volume undoes area from depth, and top width is the rate at which area grows. The rectangular-triangular and modified-basket joins match. Three new findings, all seen in gfortran runs: the rectangular-round top width uses the arc's depth as its radius (12, width 0.59–0.63 of true in the run); the filled-circular sediment perimeter is scaled by the wrong hydraulic radius, so any filled circular conduit with sediment above the midpoint stops at start-up (13, crash point 698731, and it runs with the one-line fix); and above the midpoint the filled-circular top width is scaled by the sediment's top width (14, 0.80 of true for 0.8 m of sediment in a 1 m pipe).

**Stage 5** builds SWMM5+ with gfortran (single-image coarrays) and runs its own test models through a probe build. The weir crest climbing (3), the uninitialised bottom-orifice `AoverL` (4, value 4.685e-310 in the run) and the drying-fix fraction (5) all show up in real runs. Two new findings: the last control rule's action points one link too far (10, crashes start-up or controls the wrong link), and the roadway weir reads its tables with the wrong variables and keeps flowing when dry (11). Culverts, like pumps, stop the run in this commit.

**Stage 4** closes the junction-sign question. Outlets give `dQ/dH = 0`, and pumps cannot run in this commit (finding 9). Hydraulic jumps never touch a face flowrate, and the small/zero-depth face routines run only at initialisation. Two new findings: an off-by-one in the irregular-transect table lookup (finding 8), and the pump stops (finding 9).

**Stage 3** took the four pieces stage 2 left open: weir and orifice derivatives, the junction drying fix, and the V-shape filters. The weir proof removes the assumption in the junction head-step theorem for every monotone weir law. It also finds where monotonicity fails, and turns up five more defects (findings 3–7).

**Stage 2 (same day)** added the face flowrate limiter, the junction head step and conservation fix, the zero-volume clamp and the whole-step budget. Headline: SWMM5+'s own continuity check (`utility.f90` 502-503) is exactly zero in exact arithmetic, and the default `LocalVolumeFactor = 0.49` is proved to be just under the largest value (1/2) that can never produce a negative volume.

- Engine source: [CIMM-ORG/SWMM5plus-1](https://github.com/CIMM-ORG/SWMM5plus-1), commit `afd44de` (2024-11-25, public-domain Beta)
- Prover: Lean 4.24.0, core library only (no Mathlib), the same toolchain as `swmm5-xsect-lean`
- Trust base: the Lean kernel. No `sorry`, no `native_decide`. `#print axioms` (in `check_axioms.lean`) shows only `propext`, `Classical.choice` and `Quot.sound` for all 206 theorems. Numeric facts are closed by `decide +kernel`.
- Build: `lake build` (about 10 s)

## Scope: what "a Lean proof of SWMM5+" can mean

SWMM5+ is about 88,000 lines of coarray Fortran. Most of that is not mathematics: input parsing, BIPquick partitioning across processors, packing masks, output and the EPA SWMM C interface. This project takes the kernel that every conduit element runs on every RK stage. Each kernel is a few Fortran lines, transcribed term for term into `Swmm5Plus/Defs.lean` with its file and line number. The theorems then hold for **every** rational input, not for a test set.

Not modelled yet: the coarray synchronisation of shared faces, partitioning, the output writers, and floating-point rounding. Culverts and pumps cannot run to the end in this commit; stage 10 checks their written parts. Air entrapment and the initial conditions are covered only in the parts stage 9 lists.

## What is proven

| File | Theorems | Content |
|---|---|---|
| `Defs.lean` | — | Line-by-line transcriptions: `face.f90` 1502, `update.f90` 552-604, `rk2_lowlevel.f90` 63, 92, 321-336, 382-384, 425-429, 461-463, `preissmann_slot.f90` 552-559, 588, 605-607 |
| `Interp.lean` | 20 | A face value always lies between its two element values and rises with either one. Whatever the velocity, wave speed and length, the weight limiter returns a value in `[Minimum, Maximum]`, so the face denominator is at least `2·Minimum > 0`. In subcritical flow each weight is the time a characteristic takes to cross half the element, `(L/2)/(c∓v)`. In supercritical flow the upstream weight is exactly `Maximum`, and the face value is pulled to the upstream element (upwinding). Near critical (`|v−c| ≤ ε`) the fallback branch also lands exactly on `Maximum`. |
| `Continuity.lean` | 14 | Along a link the element net flows telescope to `Q_in − Q_out + Σ lateral`. For **any** network, junction main elements with several branch faces included, total net flow is `Σ_f Q_f·(inflow count − outflow count)`, so interior faces cancel and a closed network has zero net flow. `crk2 = [0.5, 1.0]` is the explicit midpoint rule: for a linear source it matches the Taylor series through `dt²` exactly. |
| `Momentum.lean` | 17 | Every friction coefficient is `≥ 0`: Manning (both branches), Darcy-Weisbach and the minor loss. So the semi-implicit denominator is `≥ 1`, and friction alone shrinks the flow toward zero but **never reverses it, at any time step**. The explicit form reverses once `crk·dt·γ > 1`. The γ's are the textbook `g·A·Sf` terms. Spreading a link's minor loss as `K/N` per element gives exactly `K·v|v|/(2g)` over the link, whatever the element lengths. |
| `Slot.lean` | 6 | A static slot of width `g·A_full/c²` carries waves at exactly `c`, and slot depth × width × length returns the surcharge volume. `PCelerity = Target/P ≤ Target` whenever `P ≥ 1`. The dynamic-slot finding below. |
| `Findings.lean` | 4 | The dry-element finding below, as a run of the twelve assignments. |
| `Limiter.lean` | 6 | After `face_flowrate_limits_interior`, each face flow lies in `[−MaxUp, MaxDn]`. The cap is per face, so an element draining out of both faces can lose twice `LVF·(Qlat + V0/dt)`. With `LVF ≤ 1/2`, `crk ≤ 1` and `Qlat ≥ 0`, every element whose faces both went through the limiter ends each RK stage with `V ≥ 0`, whatever the face flows were. For every `LVF > 1/2` there is a case that ends negative. The default 0.49 passes with a 2% margin. |
| `Junction.lean` | 10 | `lljunction_main_dHcompute`: `dH` satisfies the linearised storage balance exactly. Every branch and overflow derivative the code builds has the damping sign, so `dH` has the sign of `Qnet` and is never larger than the pure-storage rise `Qnet·dt/A`. `lljunction_conservation_fix`: spreading the residual by area makes the new residual **exactly zero** for any branches and areas with `D ≠ 0`. The overflow sign-change restart carries the correct residual, and the later `Qstorage` recompute is consistent. |
| `Weir.lean` | 20 | Weir flow as SWMM5+ assembles it (direction from `max`/`min` of the face heads, effective head, Villemonte factor) is non-decreasing in the upstream head and non-increasing in the downstream head, for **any** monotone crest law and any submergence factor of the Villemonte shape. So both finite-difference branch terms the junction sees are `≤ 0`, which discharges the hypothesis of `dH_sign_bound`. Kernel-checked counterexamples show where it breaks: contracted weirs and side orifices crossing the crown. Finding 3. |
| `DryingFix.lean` | 7 | Finding 5: the drying fix's fraction, its `Qnet` bookkeeping and its SAVEd flag. |
| `VShape.lean` | 6 | The flowrate V-filter (on by default, `Coef = 1`) multiplies the distance to the face average by `1 − Coef`, so the default removes the spike outright. For `0 ≤ Coef ≤ 1` it stays between the old value and the average. `Coef` is not range-checked, and for `Coef > 2` it flips the spike and makes it larger. It touches element flow only, never a face flux or a volume. |
| `Tables.lean` | 5 | The linear part of the table lookup is monotone wherever the table is. The first-two-cell quadratic correction is not (observation O3). Finding 8: the irregular-transect lookup's off-by-one. |
| `Jump.lean` | 5 | The two hydraulic-jump tests are exact mirrors and never both hold. `jump_enforce` leaves the face flowrate untouched. Outlets contribute a zero junction term. The zero-depth face clamp gives a dry element no outflow. |
| `Budget.lean` | 8 | CC elements in the conservative stage and JM elements in `junction_main_volume_advance` are the same finite volume. The zero-volume clamp books exactly what it adds as `VolumeArtificialInflow`. Summed over any network: new volume = old + `dt`·(boundary face flux + lateral + overflow) + artificial inflow, which is the engine's `globalDiff = 0`. `crk(2) = 1` is exactly what lets CC and JM elements share a face flux. |
| `Geometry.lean` | 26 | Rectangular, trapezoidal, triangular and parabolic channels: depth from volume undoes area from depth for every depth ≥ 0 (the trapezoid's and parabola's roots passed in as `q ≥ 0` with `q² = x` or `q³ = x²`). Top width is the derivative of area: `A(y₂) − A(y₁) = ½(T₁ + T₂)(y₂ − y₁)` exactly for straight sides, and between `T(y₁)Δy` and `T(y₂)Δy` for the parabola. Side terms are true side lengths `y√(1+s²)`. Above full the channel continues as vertical walls with matching volume and perimeter. Rectangular-triangular and modified-basket joins match in area and top width. Findings 12, 13 and 14, and the perimeter branch gaps (observation O6). |
| `TimeStep.lean` | 22 | `tl_DT_standard`: with CFL proportional to dt, no branch returns a step whose CFL exceeds `CFL_hi`; the conditions under which the decrease factor never binds and the increase factor always does, met by the defaults. `tl_roundoff_DT` rounds down and keeps more than 4/5 of any step above 0.1 s. Findings 15, 16, 18, 19 and the negative-inflow clamp. |
| `Storage.lean` | 9 | Functional storage: the depth formulas for exponent 0 and exponent 1 (positive coefficient) invert the volume integral exactly; with a zero coefficient the exponent-1 root is 0/0. Tabular storage: the linear depth–volume chord lies above the trapezoid-integral volume by at most `(A₂ − A₁)·Δd/8`. Irregular channels: finding 22. |
| `AirInit.lean` | 7 | Air-pocket θ-step: the head rises when the pocket is compressed and falls (staying positive) when it expands; first-order agreement with the polytropic law. The vent choking ratio 1.893 is κ = 1.4's, not κ = 1.2's 1.771561. Initial heads lie between the node heads; the depth–volume correction is exact in one step for constant width. |
| `Culvert.lean` | 6 | Culvert inlet control: submerged and form-2 flows invert the FHWA relations; the submergence head is the `Ku·Q/(A·√D) = 4` boundary; the transition blend meets both ends and stays between them. Pump ramp-up keeps flow between 0 and the curve value. |

## Findings

### 1. Default dynamic slot: the width is computed as 0/0 = NaN whenever the slot volume does not change over a step

`Method = DynamicSlot` is the default (`define_settings.f90` 224). The width is computed indirectly:

```fortran
! preissmann_slot.f90 603-608
where (volume(thisP) > fullVolume(thisP))
    !% --- find the change in slot depth
    dSlotDepth(thisP) = (dSlotArea(thisP)  * (PCelerity(thisP) ** twoI)) / (grav * (fullArea(thisP)))
    !% --- find the slot width
    SlotWidth(thisP) =  dSlotArea(thisP) / dSlotDepth(thisP) 
endwhere 
```

- `dynamic_width_eq_static`: whenever `dSlotArea ≠ 0` this is identically `g·A_full/c²`, the static-slot formula.
- `dynamic_width_zero_denominator`: the denominator is zero **exactly** when `dSlotArea = 0`, i.e. a surcharged element whose slot volume is the same as at the last step (steady surcharge).
- **Engine check** (`engine/probe.f90`, the lines above copied verbatim, gfortran, IEEE `real(8)`): `dSlotArea = 1e-6` gives `SlotWidth = 3.424344e-2`, which equals `g·Af/c²`. `dSlotArea = 0` gives `SlotWidth = NaN`.
- **Impact, as far as this commit goes:** the only later reader of the CC `SlotWidth` is the output writer (`output.f90` 526, `isSlotWidthOut`). The V-shaped adjustment recomputes the width itself from `dSlotArea/dSlotDepth` (`preissmann_slot.f90` 745). So engine state is not affected, but a SlotWidth output column will show NaN for steadily surcharged pipes. Line 745 uses the same quotient, followed by `min(sqrt(g·Af/SlotWidth), Target)` at 747, and gfortran's `min(NaN, 15)` returns NaN (`probe_output.txt`). That routine only runs when the V-shaped head adjustment is on, and it is off by default (`Adjust%Head%ApplyYN = .false.`, commented "BUG IN CODE FOR ADJUSTMENT").
- **Fix:** `SlotWidth = (grav * fullArea) / (PCelerity ** twoI)`. Lean proves it gives the same width for every other input.

### 2. The dry-element block in `update_interpweights_CC` writes `w_dQ` twice, never writes `w_dH`, and its geometry and head lines are dead

```fortran
! update.f90 606-626
!% --- limiters below zero depth
where (elemR(thisP,er_Depth) .le. setting%ZeroValue%Depth)
    w_uQ(thisP) = setting%Limiter%InterpWeight%Maximum
    w_dQ(thisP) = setting%Limiter%InterpWeight%Maximum
    w_uG(thisP) = setting%Limiter%InterpWeight%Maximum
    w_dG(thisP) = setting%Limiter%InterpWeight%Maximum
    w_uH(thisP) = setting%Limiter%InterpWeight%Maximum
    w_dQ(thisP) = setting%Limiter%InterpWeight%Maximum
endwhere
...
w_uG(thisP) = w_uQ(thisP)
w_dG(thisP) = w_dQ(thisP)
w_uP(thisP) = w_uQ(thisP)
w_dP(thisP) = w_dQ(thisP)
...
w_uH(thisP) = onehalfR * length(thisP)
w_dH(thisP) = onehalfR * length(thisP)
```

- `dry_block_only_Q_matters`: dropping the four lines that set `w_uG`, `w_dG`, `w_uH` and the second `w_dQ` changes no final weight.
- `dry_block_skips_dH`: the block never touches `w_dH`. The last line was almost certainly meant to be `w_dH`.
- `dry_head_weights`: a dry CC element always ends with head weights `L/2`, not `Maximum`.
- **Engine check:** the probe prints `w_uH, w_dH = 1.0E+08, -1.0` after the block (the `w_dH` sentinel untouched), then `5.0, 5.0` at the end.
- **Why it matters:** the junction-branch routine handles a dry branch differently. It sets all six weights to `Maximum` and `cycle`s (`update.f90` 303-311), so there the neighbour's head wins. For a dry CC element the face head is a length-weighted mean of the dry element's head and the wet neighbour's. That difference may be intended: the comment at 623-624 says head "uses length scale interpolation. This shouldn't need limiters". The code cannot tell us which, so this is a question for the SWMM5+ authors, not a claimed bug.

### 3. A partly open weir's crest climbs on every call until the weir shuts

`weir_effective_head_delta` raises the crest for a partial setting. But `Zcrest` there is a pointer to the **stored** crest, which is set once at initialisation and never reset:

```fortran
! weir_elements.f90 345, 355-356
Zcrest                => elemSR(eIdx,esr_Weir_Zcrest)
...
!% --- adjust weir crest height for partially open weir
Zcrest = Zcrest + (oneR - CurrentSetting) * EffectiveFullDepth
```

EPA SWMM 5.2.4 does this on a local variable, from the full depth:

```c
// link.c 2255
hcrest += (1.0 - Link[j].setting) * Link[j].xsect.yFull;
```

- `crestAfter_closed`: after `n` calls the crest is `zc0 + n·(1−s)·s·D`. That grows without bound for any setting `0 < s < 1`.
- `crest_reaches_crown`, `crest_half_open_two_steps`: it reaches the crown once `n·s·(1−s) ≥ 1`. `weir_toplevel` runs at least once per RK stage (`runge_kutta2.f90` 210), so a half-open weir is shut within two time steps.
- `crest_first_call_differs`: even the first call is wrong. The offset is `(1−s)·s·D` (it uses `EffectiveFullDepth = s·D`), not `(1−s)·D`.
- **Engine check** (`probe3_output.txt`): crest 10.0 m, depth 1 m, setting 0.5, head 10.9 m. The crest goes 10.25, 10.50, 10.75, 11.00 over four calls, and the effective head goes 0.65, 0.40, 0.15, 0. SWMM5 holds the crest at 10.50.
- **Reach:** any model whose control rules set a transverse, side-flow, V-notch or trapezoidal weir below 1 (`control_hydraulics.f90` 369 → `weir_set_setting`).
- **Fix:** use a local crest, `ZcrestEff = Zcrest + (1 − s)·FullDepth`, as SWMM5 does.

### 4. Bottom orifices read an uninitialised variable for their critical depth

```fortran
! orifice_elements.f90 643, 668  (orifice_critical_head_and_depth)
real(8)             :: AoverL
...
CriticalDepth = DischargeCoeff / SharpCrestedWeirCoeff * AoverL
```

`AoverL` is computed only in a **different** subroutine, `orifice_effective_full_area` (lines 591-616), and thrown away there as a local. Here it is a fresh local that is never assigned. `gfortran -Wall -O2` reports `'aoverl' is used uninitialized` (`probe4_compiler_output.txt`). Every bottom orifice (`ic_lowlevel.f90` 3856) therefore takes its weir/orifice switch point, `FractionCritDepth = min(EffectiveHeadDelta / CriticalDepth, 1)`, from whatever is in that stack slot. If the slot holds 0, the weir regime never happens and the orifice always uses full orifice flow. The result depends on compiler and optimisation level. No Lean theorem here: this is a fact about the code, not about the numbers. **Fix:** pass `AoverL` out of `orifice_effective_full_area`, or store it in `elemSR`, as EPA SWMM stores `hCrit` (`link.c` 1786-1793).

### 5. The junction drying fix scales outflows by the wrong fraction, books `Qnet` with the wrong sign, and keeps a stale flag

```fortran
! junction_lowlevel.f90 1897, 1910, 1924-1941, 1949-1953
logical          :: isLateraOutflow = .false.
...
Vdelta = elemR(JMidx,er_Volume_N0) + Qnet*dt - tenR*Vzero
...
if (-Qout * dt < -Vdelta) then 
    Qproportion = zeroR
    ...
else 
    Qproportion = Vdelta / (Qout * dt)  
end if
...
    Qnet = Qnet - elemR(JMidx+kk,er_Flowrate)
    elemR(JMidx+kk,er_Flowrate) =  elemR(JMidx+kk,er_Flowrate) * Qproportion
    Qnet = Qnet + elemR(JMidx+kk,er_Flowrate)
```

With `A = −Qout·dt` (the outflow volume) and `B = −Vdelta` (the shortfall):

- `drying_code_result`: the coded fraction `B/A` leaves the junction `A − 2B` above the `10·Vzero` target. It undershoots whenever more than half the outflow has to go.
- `drying_correct_fraction`: `1 − Vdelta/(Qout·dt)` lands exactly on the target. The two agree only at `B = A/2`.
- `drying_negative_example`: 1 m³ stored, 3 m³/s out, nothing in, `dt = 1 s`. The code keeps 2 m³/s and the junction ends at **−1 m³** (probe: the same).
- `drying_qnet_bookkeeping`: `Qnet` is updated with `Q` instead of `branchsign·Q`. For a downstream branch the returned `Qnet` is low by `2(1−p)Q`, and it goes straight into the head step. The probe returns −4 against a true −2.
- `drying_flag_sticks`: a declaration with an initialiser is implicitly `SAVE` in Fortran. `isLateraOutflow` is only ever set `.true.`, so after the first junction with a lateral outflow, every later drying fix also scales lateral **inflows**.
- **What saves the run:** the zero-volume clamp books the negative volume as artificial inflow, so the run goes on and `globalDiff` still closes. But the water is invented.

### 6. Side-flow weir with a flap gate drops the crest-length exponent

```fortran
! weir_elements.f90 608-615, weir_non_surcharge_flow, case (side_flow), FlowDirection > 0
Flowrate = real(FlowDirection,8) * (CrestLength ** &
    WeirCrestExponent) * CoeffRectangular * (EffectiveHeadDelta ** WeirExponent)
if (hasFlapGate .and. ApplyHeadlossCorrection) then
    call weir_get_flapgate_headLoss (eIdx, inCol)
    Flowrate = real(FlowDirection,8) * CrestLength * CoeffRectangular  * (EffectiveHeadDelta ** WeirExponent)
end if
```

The flap-gate recompute uses `CrestLength`, not `CrestLength ** 0.83` (the EPA SWMM side-flow law, `link.c`). For a 4 m crest the flow is 26.6% too high before the head loss is applied (probe: ratio 1.266 = 4^0.17). **Fix:** keep `CrestLength ** WeirCrestExponent` in the second line.

### 7. Two flow laws are not monotone, so their finite-difference `dQ/dH` can have the wrong sign

The junction head step needs every branch derivative to have the damping sign (stage 2). `Weir.lean` proves it does for every monotone weir law. Two laws in the code are not monotone. Both formulas are inherited from EPA SWMM, but SWMM5 takes an analytic derivative on each piece, while SWMM5+ takes a finite difference straight across the defect:

- `contracted_weir_not_monotone`: crest length `max(0, L − 0.1·Nc·h)` makes `Q` fall once `h > 0.6·L/(0.1·Nc)`. With a 1 m crest and two contractions that is above 3 m of head. Probe: `dQ/dH` = +1.84 at 1 m, −1.85 at 4 m. Rare: the weir opening must be taller than about 3× its crest length.
- `side_orifice_jump_down`: a submerged side orifice changes from weir flow with the Villemonte factor to orifice flow as the head passes the crown. With tailwater at 98% of the opening the flow **drops** about 23% across the switch. The kernel checks the exact rational inequality; the probe gives 0.809 → 0.625. A 0.01 m finite difference straddling the crown is strongly negative. This is plausible in surcharged systems.

### 8. The irregular-transect lookup reads one entry past the table when the section is full

```fortran
! xsect_tables.f90, xsect_table_lookup_array
position(thisP) = int(normalizedInput(thisP) / delta) +oneI
where (position(thisP) .LT. oneI)
    position(thisP) = oneI
    normalizedInput(thisP) = zeroR
elsewhere (position(thisP) .GT. nItems)
    position(thisP) = nItems-1
    normalizedInput(thisP) = oneR
endwhere
... table(tidx(kk),position(kk) + oneI) ...
```

- `position_window`: every input from exactly 1 up to `1 + δ` gives position `nItems`. That passes `.GT. nItems`, so the interpolation reads `table(·, nItems + 1)`.
- `ge_clamp_safe`: the `.GE.` clamp used by the other two lookup versions keeps every index in range.
- **Engine check** (`probe5_output.txt`, `gfortran -fcheck=bounds`): `x = 0.999` reads entry 51. `x = 1.0` stops with `Index '52' of dimension 2 of array 'table' above upper bound of 51`. Without bounds checking it silently reads neighbouring memory.
- **Fix:** `elsewhere (position(thisP) .GE. nItems)`.

### 9. Pumps stop the run, and the type 3 derivative mixes depth and lift

Every pump routine ends in an uncommented `stop` (`pump_elements.f90` 264, 392, 486, 538). Each follows the authors' own message, for example `'NEED DqDh downstream'`, so pumps are known to be unfinished. Behind the type 3 stop, the derivative looks up two different variables:

```fortran
! pump_elements.f90 438, 459-460, 469-475
Head = max((dnHead - upHead), zeroR)
call util_curve_lookup_singular( &
    CurveID, er_Head, er_Flowrate, curve_pump_Xvar, curve_pump_flowrate,1)
tempDepth = Depth + dH
call util_curve_lookup_singular( &
    CurveID, er_Temp02, er_Temp01, curve_pump_Xvar, curve_pump_flowrate,1)
dQdH_upstream = (tempFlowrate - Flowrate) / dH
```

The base flow is read at the lift, the perturbed flow at upstream depth + 0.001. Fix this before the stop comes out.

### 10. The last control rule's action is stored one link too far (seen in a full run)

```fortran
! control_hydraulics.f90 699-715
do while (success == 1)
    isThen = 1
    call interface_controls_get_action_data (location (kIdx), attribute(kIdx), &
        thisActionLevel, rr, success,isThen)
    if ((success) .and. (rr < nRules-1)) kIdx = kIdx +1
end do
! interface.f90 793
if (location .ne. nullvalueI) location = location + 1
```

For the last rule `kIdx` stays put, so the failed call that ends the loop shifts the stored location a second time. `ControlRules.lean`: one rule on EPA link `a` is stored as `a + 2` (`last_rule_off_by_one`), and a second action in the last rule overwrites the first (`last_rule_two_actions`). Full run: one rule on a weir stops start-up with `action point 11` / `CODE ERROR action point does not match link indexes`. When the shifted index is a real link, the wrong link gets the setting silently. Fix: shift only when `success == 1`, and give every action its own slot.

### 11. Roadway weir: wrong table variables, and flow kept when dry (seen in a full run)

```fortran
! roadway_weir_elements.f90
if (HeadUp > zeroR) then
    ...
    Flowrate = real(FlowDirection,8) * cD * RectangularBreadth * (HeadUp ** 1.5)
end if
...
hOverL = HeadUp / RoadWidth
    disCoeff = get_table_val(hOverL, Cd_LowPaved, N_Cd_LowPaved)
...
dnHoverL = HeadDn / RoadWidth
    subFactor = get_table_val(dnHoverL, Sf_Paved, N_Sf_Paved)
```

EPA `roadway.c` reads the low-head table at the head itself, and the submergence table at `HeadDn/HeadUp`. `submergence_ignored`: SWMM5+ applies no submergence until the tailwater reaches 80% of the road width. A 10 m road with 0.50 m upstream and 0.49 m downstream gets factor 1.00 instead of 0.60, so the flow is 67% high. `stale_flow_when_dry`: when `HeadUp ≤ 0` the old flow is kept. Full run (`extran4_roadway.inp`): dry calls keep a non-zero flow (1.2e-7 m³/s here, because the head recedes smoothly to the road).

### 12. Rectangular-round conduit: the top width in the rounded bottom uses the arc's depth as its radius (seen in a full run)

```fortran
! rectangular_round_conduit.f90, rect_round_topwidth_from_depth (same pointer in geometry_lowlevel.f90 llgeo_rect_round_topwidth_from_depth_singular)
yBot        => elemSGR(:,esgr_Rectangular_Round_Ybot)
rBot        => elemSGR(:,esgr_Rectangular_Round_Ybot) 
...
topwidth(thisP) = twoR * sqrt(depth(thisP) * (twoR * rBot(thisP) - depth(thisP)))
```

`rBot` should point at `esgr_Rectangular_Round_Rbot`. `rect_round_topwidth_ok_iff_semicircle`: the coded width is right at the top of the arc only for a semicircular bottom. Full run (`rect_round.inp`, 1.0 m wide, 1.5 m high, 0.625 m bottom radius): the coded width is 0.59–0.63 of the true chord in every call in the arc, e.g. 0.407 m against 0.693 m at 0.105 m depth. Top width feeds the hydraulic depth `A/T` used for the wave speed, the time step and the limiters, so the wave speed is about 25% high in the arc. Areas and volumes are unaffected.

### 13. Filled circular: the sediment perimeter uses the flow section's hydraulic radius, and conduits filled above the midpoint cannot start (seen in full runs)

```fortran
! ic_lowlevel.f90, filled circular block; fullHydRadius => elemR(:,er_FullHydRadius), set from the link at 4993
bottomHydRadius                                             &
    = llgeo_tabular_from_depth_singular                     &
        (mm, elemR(mm,er_SedimentDepth), fullHydRadius(mm), &
        setting%ZeroValue%Depth, zeroR, RCirc )   
...
elemSGR(mm,esgr_Filled_Circular_bottomPerimeter) &
    = elemSGR(mm,esgr_Filled_Circular_bottomArea) / bottomHydRadius
```

`RCirc` is normalised by the whole pipe's `D/4`, but `er_FullHydRadius` holds EPA's revised `rFull` for the flow section above the sediment (0.197 m, 0.131 m and 0.072 m for 0.3, 0.6 and 0.8 m of sediment in a 1 m pipe, against 0.25 m). The sediment arc is overstated by `0.25/rFull`. `filled_sediment_perimeter`: the coded flow perimeter is right only if the two radii are equal. `filled_perimeter_negative_example`: with 0.8 m of sediment it is negative at the sediment surface. Full runs: 0.3 m and 0.45 m of sediment run; 0.55, 0.6 and 0.8 m stop in `IC_uniformtable_array` with crash point 698731. With the lookup normalised by `esgr_Filled_Circular_TotalPipeHydRadius` all three run every step (`engine-run/port/FIXTEST.md`). Below the midpoint the model runs with a flow perimeter that is too small (about 0.61 m against 0.92 m at the sediment surface for 0.3 m of sediment), so its conveyance is too high.

### 14. Filled circular: above the midpoint the top width is scaled by the sediment's top width (seen in a full run)

```fortran
! ic_lowlevel.f90 5225-5231
elemR(thisP,er_BreadthMax)          = elemSGR(thisP,esgr_Filled_Circular_bottomTopwidth)
! filled_circular_conduit.f90, filled_circular_topwidth_from_depth
topwidth(thisP) = max(topwidth(thisP) * breadthMax(thisP), setting%ZeroValue%Topwidth)
```

`TCirc` is normalised by the diameter, as EPA's `wMax = yFull` is. `filled_topwidth_scale`: `D² − Bsed² = (D − 2s)²`, so the sediment top width is below the diameter for every sediment depth except `D/2`. Full run with 0.8 m of sediment (after the finding 13 fix, so it starts): coded top width 0.800 of the circle's at every traced depth. Below the midpoint `BreadthMax = D` and the two agree to 0.02%.

### 15. Re-fetching an inflow table passes an uninitialised time to the pattern clock, and the run stops (seen in a full run)

```fortran
! timeloop/boundary_conditions.f90 338-411 (bc_fetch_flow); interface.f90 2790-2878 (interface_get_next_inflow_time)
real(8)             :: new_inflow_time
...
if (bc_level == 0) then
    ...
    new_inflow_time = BC%flowTimeseries(bc_idx, 1, brts_time)
else
    !% --- on subsequent fetches we set the last value as the new first value
    BC%flowTimeseries(bc_idx, 1, brts_time)  = BC%flowTimeseries(bc_idx, NN, brts_time)
    BC%flowTimeseries(bc_idx, 1, brts_value) = BC%flowTimeseries(bc_idx, NN, brts_value)
end if
do ii = 2, NN
    new_inflow_time = interface_get_next_inflow_time(bc_idx, new_inflow_time,  timeEndEpoch)
```

TimeStep.lean. refetch_negative_interval: the re-fetched table seen in the engine (10800, 3600, 7200, 10800 s) has a first interval of -7200 s, so min(smallestTimeInterval, dt) in tl_limit_DT is negative. FULL RUNS of dwf_free.inp (inflow node with an hourly dry-weather pattern; settings.json stores 4 BC time slots so the table is re-fetched every 3 hours). On re-fetch new_inflow_time holds 7.06e-313 (plain build) or NaN (-finit-real=snan), not the last stored time 10800 s. The next pattern time is taken from about 0 s, the table becomes 10800, 3600, 7200, 10800 s, the smallest BC interval is -7200 s, and the run stops at 10800.5 s with 'EXITING ON TIME STEP ERROR -- PROBABLY BLOWING UP DUE TO EXCESSIVE HEAD' (crash point 1123938) at CFL 0.45. Setting new_inflow_time to the last stored time on re-fetch lets the same model run all 12 hours. A run without a pattern re-fetches without harm. Any inflow with a pattern whose table needs more than BC.TimeSlotsStored entries (default 1000: about 42 days of an hourly dry-weather pattern) stops at the first re-fetch, with a message that blames the hydraulics. Fix: On a re-fetch set new_inflow_time = BC%flowTimeseries(bc_idx, 1, brts_time) after copying the last value down.

### 16. Head boundary interpolation tests the time in the flow table (seen in a full run)

```fortran
! timeloop/boundary_conditions.f90 690-697 (bc_interpolate_timeseries)
if (Timeseries(bc_idx, lower_idx, brts_time) == tnow) then
    interpout = Timeseries(bc_idx, lower_idx, brts_value)
    return
elseif (BC%flowTimeseries(bc_idx, upper_idx, brts_time) == tnow) then
    interpout = Timeseries(bc_idx, upper_idx, brts_value)
    return
end if
```

TimeStep.lean. head_interp_uses_flow_table: stage 9.8 m at 0 s and 10.6 m at 3600 s, and a flow series with a point at 1800 s; at 1800 s the code returns 10.6 m where the interpolated stage is 10.2 m. FULL RUN of two_tide_outfalls.inp (one inflow, two stage-series outfalls) with boundary_conditions.f90 compiled -fcheck=bounds: 'At line 694 ... Index 2 of dimension 1 of array bc%flowtimeseries above upper bound of 1'. With more stage-series outfalls than inflow BCs the routine reads outside the flow table (undefined data, possible crash). Otherwise a stage jumps to its next value whenever the model time hits a time in the corresponding flow table. Fix: Use Timeseries(bc_idx, upper_idx, brts_time) in the second test.

### 17. The inflow-BC time-step limiter mixes per-BC arrays with the whole element depth column (seen in a full run)

```fortran
! timeloop/timeloop.f90 1474-1603 (tl_limit_BCinflow_dt)
where (BCQ > zeroR)
    PlanArea = elemR(BCelemIdx,er_Length) * elemR(BCelemIdx,er_BreadthMax)
    HeightRise = BCQ * thisDT / PlanArea
endwhere
where ((HeightRise > setting%SmallDepth%BCInflowSmallDepth)                   &
    .and.                                                                     &
    (elemR(:,er_Depth) < twoR * setting%SmallDepth%InflowSmallDepthMultiplier &
                              * setting%SmallDepth%BCInflowSmallDepth))
    DTlimit = setting%SmallDepth%InflowSmallDepthMultiplier  &
            * setting%SmallDepth%LateralInflowSmallDepth * PlanArea / BCQ
endwhere
```

None: this is array conformance, shown by the compiler's bounds check. FULL RUN of two_tide_outfalls.inp with timeloop.f90 compiled -fcheck=bounds: 'At line 1543 ... Array bound mismatch for dimension 1 of array elemr (42/1)'. HeightRise has one entry per inflow BC; elemR(:,er_Depth) has one per element. The depth test for inflow BC k reads element k, not the element the BC feeds (it should be elemR(BCelemIdx,er_Depth)). The limit itself uses the lateral-inflow small depth, not the BC one its test uses. Non-conforming Fortran, so the result depends on the compiler. Fix: Index the depth by BCelemIdx and use BCInflowSmallDepth in the limit.

### 18. The head-BC inflow limiter stops at the first outfall that drains (seen in a full run)

```fortran
! timeloop/timeloop.f90 1625-1640 (tl_limit_BChead_inflow_dt)
do ii=1, N_headBCnode
    ...
    if (Qface .ge. zeroR) exit  !% --- no dt limit if this is an outflow
```

TimeStep.lean. limiter_exit_le: visiting every head BC never gives a larger step than the early exit. limiter_exit_example: outfall 1 drains, outfall 2 flows back and would allow 5 s; the code keeps 60 s. FULL RUN of two_tide_outfalls.inp (probe build): outfall 2's stage rises above its pipe and flows back in (Qface -1.0e-4 to -2.3e-3 m3/s, upstream depth from 0.1 mm), while outfall 1 drains; the limiter skips outfall 2 on more than 1000 calls. Backflow from a tide or stage at the second or later outfall is not limited while the first outfall drains, so a dry pipe can be filled faster than the limiter intends. Fix: cycle instead of exit.

### 19. Dry-weather patterns: the first pattern in the file is ignored, and weekends multiply the hourly and weekend factors (seen in a full run)

```c
// interface/api.c 398-438 (api_get_flowBC); interface/interface.f90 2708-2745 (interface_get_BC_resolution)
for(ii=0; ii<4; ii++)
{
    // jj is the pattern #
    jj = Node[node_idx].dwfInflow->patterns[ii];
    if (jj > 0)
    {
        ...
            case HOURLY_PATTERN :
                total_factor *= Pattern[jj].factor[thour];
            case WEEKEND_PATTERN :
                if ((tweekday == 1) || (tweekday == 7))
                    total_factor *= Pattern[jj].factor[thour];
```

TimeStep.lean. dwf_pattern_zero_ignored: a pattern with index 0 gives factor 1. dwf_weekend_double: on a weekend with both patterns SWMM5+ gives hourly x weekend, EPA's inflow_getDwfInflow gives the weekend factor alone. dwf_weekday_agree: weekdays with indices above 0 agree. FULL RUNS: dwf_pattern.inp (hourly pattern defined first) prints 'unexpected else in interface_get_BC_resolution at 3987044' and the inflow stays 0.09999 m3/s all day. dwf_pattern_second.inp (same pattern, defined second) starts at 0.075 m3/s and follows the pattern. A model whose dry-weather pattern is the first one in [PATTERNS] runs with no pattern at all, and weekend flows are wrong wherever both an hourly and a weekend pattern are used. The external-inflow branch of the same routine tests pp >= 0, as EPA does. Fix: Test jj >= 0 (and p1..p4 >= 0 in interface_get_BC_resolution), and use the weekend factor in place of the hourly one on weekends.

### 20. Settings file: CFL_inflow_max is stored into CFL_lo, and the template's CFL keys are never read

```fortran
! definitions/define_settings.f90 2550-2553; definitions/settings_full_template.json 252-262
!%                       CFL_inflow_max
call json%get('VariableDT.CFL_inflow_max', real_value, found)
if (found) setting%VariableDT%CFL_lo = real_value
...
"VariableDT" : {
    "CFL_hi_max" : 0.6,
    "CFL_target" : 0.5,
    "CFL_lo_max" : 0.4,
    "CFL_inflow_max" : 0.4,
```

None (settings reading). Not run. Read from the code: the reader looks for VariableDT.CFL_hi and VariableDT.CFL_lo, the template writes CFL_hi_max and CFL_lo_max, and with JSON_CheckAllInputYN on the run would stop on the missing keys. A user who sets CFL_inflow_max changes the lower CFL band instead, and cannot change CFL_inflow_max at all. The template's CFL_hi_max and CFL_lo_max have no effect. The shipped values happen to equal the defaults (0.4), so nothing changes until someone edits them. Fix: Store CFL_inflow_max into CFL_inflow_max, and make the key names match.

### 21. Functional storage with a zero coefficient and exponent 1 reports itself full (seen in a full run)

```fortran
! geometry/storage_geometry.f90 67-80 (storage_functional_depth_from_volume)
if (aExpon == oneR) then
    !% --- for aExpon = 1 we have a quadratic relationship
    aa =  aCoeff/(aExpon + oneR)
    bb => aConst
    vv => volume
    ...
    depth = (- bb + sqrt(bb**2 + fourR * aa * vv) ) / (twoR * aa)
...
!% --- limit depth to the full depth of the element
depth = min(depth,fulldepth)
```

Storage.lean. func_quadratic_roundtrip: with a positive coefficient the root is the exact inverse of V = C*d + (a/2)*d^2. func_quadratic_zero_coeff: with aCoeff = 0 the numerator -C + sqrt(C^2) and the denominator 2*(0/2) are both zero. func_zero_coeff_true_depth: the depth should be V/C. FULL RUN of func_storage.inp (storage S1, FUNCTIONAL 0 1 100, i.e. a constant 100 m2 plan area): S1's depth is 3.000 m (its full depth) at every traced step while it holds 0.0099 to 0.18 m3, which is 0.1 to 1.8 mm of water. The same area written FUNCTIONAL 0 0 100 (func_storage_exp0.inp) gives depths of 0.099 to 0.41 mm, as it should. The 0/0 is NaN, and gfortran's min(NaN, fulldepth) returns fulldepth. A storage unit described as constant area with exponent 1 sits at full depth from the first step, so its head drives water out of it and the network around it is wrong. EPA's node.c treats aCoeff <= 0 as constant area. Fix: Treat aCoeff == 0 like aExpon == 0 (depth = volume / aConst) before the quadratic branch.

### 22. Irregular channels take the hydraulic radius from the top-width table, and above full set the top width to a depth (seen in a full run)

```fortran
! geometry/irregular_channel.f90 151-226 (irregular_perimeter_and_hydradius_from_depth) and 90-146 (irregular_topwidth_from_depth)
thisTable      => transectTableDepthR(:,:,tt_width)
...
!% --- lookup the hydraulic radius
call xsect_table_lookup_array (hydradius, normInput, thisTable, thisP)
!% --- convert to physical hydraulic radius
hydradius(thisP) = hydradius(thisP) * transectR(tidx(thisP),tr_hydRadiusFull)
...
! irregular_topwidth_from_depth, AllowChannelOverflowTF = .false. (the default)
where  (volume(thisP) >= fullvolume(thisP))
    !% --- volume above max level is rectangular at max breadth
    topwidth(thisP) = llgeo_openchannel_depth_above_full_pure(thisP)
endwhere
```

Storage.lean. irregular_hydradius_uses_width: at zero depth the coded hydraulic radius is (b/Tmax)*R_full > 0 where the hydraulic-radius table gives 0. irregular_example: the engine's values at 0.124 m give a coded radius 2.8 times the table's. irregular_topwidth_overfull_is_depth: the overfull top width is Dfull + excess/(L*Bmax), a depth. FULL RUNS of irregular_inbank.inp and irregular_overfull.inp (transect T1: 4 m bottom, 10 m top, 1 m deep). The coded hydraulic radius is 0.278 m at 0.1 mm depth (table value 0.0001 m), 0.320 m against 0.113 m at 0.12 m depth, 0.465 m against 0.370 m at 0.48 m and 0.652 m against 0.643 m at 0.94 m. Overfull, the top width is 1.0007 to 1.018 m against a 10 m BreadthMax. Initialisation (initial_condition.f90 1610) uses tt_hydradius correctly, so only the time loop is affected. Every irregular channel runs with a hydraulic radius that is too large below full (2.8x at an eighth of full depth, so about twice the Manning conveyance), worst at shallow depth. Above full its top width is about one-tenth of the true value in this case, which overstates the hydraulic depth and wave speed. Fix: Point thisTable at transectTableDepthR(:,:,tt_hydradius) for the hydraulic radius, and use llgeo_openchannel_topwidth_above_full_pure for the overfull top width.

### Observation O3: the first-two-cell quadratic correction can make a lookup non-monotone

`quad_lookup_dips`: the non-decreasing table `0, 1, 1, 5` gives 0.5 halfway through cell 2, below the 1 at its start. This is the EPA SWMM `lookup` algorithm, so it is inherited. Smooth built-in shapes do not trigger it; an irregular transect with a bench near the bottom can.

### Observation O6: geometry details that are not findings

`llgeo_rect_round_area_from_depth_singular` declares `real :: theta` (single precision): the area error is 1e-4 relative at 0.1 mm depth and below 1e-6 above 1 cm. `perimeter_gap`: the singular rect-round perimeter tests `depth < yBot` then `depth > yBot`, and the rectangular-closed one tests `< ZeroValue%Depth` then `> ZeroValue%Depth`, so an exact hit on the break returns the full-conduit perimeter; the depth clamps use `0.99*ZeroValue%Depth`, so this needs an exact hit. The circular-family tables are default-real literals (single-precision values). The power-function channel is stubbed. Trapezoidal depth-from-volume has no guard for two vertical sides (not run).

### Observation O7: boundary-condition and time-step details that are not findings

Negative inflow values are set to 0 by flowValue = abs(max(flowValue, 0)); the 'ILLEGAL NEGATIVE INFLOW' check after it can never fire (negative_check_dead), and EPA SWMM accepts negative inflows. Pattern values are interpolated linearly between the times the BC table stores, so an hourly dry-weather pattern becomes a ramp where EPA holds each hour's value; daily volumes agree, timing shifts by up to half an hour. tl_roundoff_DT's comments say two and three decimal places where the code keeps one and two (roundDT_one_decimal), and 5.99 s becomes 5 s. tl_DT_standard leaves minCFL unset when Limiter.Dt.UseLimitMaxYN is false (the default is true). The fail-on-minimum check uses newDT <= Minimum, so any step the minimum limiter sets ends the run when FailOnMinYN is on (the default).

### Observation O8: storage details that are not findings

Tabular storage integrates the area table into volume with EPA's trapezoid rule, including the triangle from the origin to the first point, but recovers depth from volume by linear interpolation; within a table interval that chord lies above the true volume by at most (A2 - A1)*dDepth/8 (tabular_chord_gap_le). The functional curve built for other exponents has Junction.FunStorageN = 10 rows by default, so the same chord effect applies there. storage_plan_area_from_volume uses return where cycle is meant for implied and no-storage junctions, but every caller passes a pack of one storage type, so it cannot fire.

### Observation O9: air entrapment and initial-condition details that are not findings

Air tracking is off by default. The vent flow switches to the choked formula at absHead >= 1.893*atmHead, the critical ratio for kappa = 1.4 (choke_ratio_kappa_14), but the default polytropic exponent is 1.2, whose ratio is 1.1^6 = 1.7716 (choke_ratio_kappa_12); between the two the subsonic formula is used, at most 0.31% below the choked flow, with a 0.31% step at 1.893. In airpocket_pressure_head, alpha and beta are declared default real (single precision), and both the pressure and the air-mass updates use dt/2 per Runge-Kutta stage with the crk-weighted forms commented out. bc_fetch_head passes an uninitialised new_head_time like finding 15, but interface_get_next_head_time only uses it in an error message, so it is harmless. IC_junction_plan_area treats RECT_ROUND and RECT_TRIANG (closed shapes) as open channels, taking their top width at LargeBranchDepth rather than their maximum breadth.

### Checked and fine

- **A NaN velocity does not poison the weights.** `abs(NaN) > ε` is false, so the `elsewhere` fallback fires and both weights come out exactly `Maximum` (probe, element 4).
- **Implicit friction never reverses flow.** At `dt·γ = 3` the probe gives `+0.25` against an explicit `−2.0`. At `dt·γ = 1000` it gives `+9.99e-4` against `−999`.
- **The CC subcritical weights match the characteristic times.** With `v = 0.5`, `c = 2` and `L = 10`, the probe gives `w_uQ = 3.333` and `w_dQ = 2.000`, equal to `(L/2)/(c−v)` and `(L/2)/(c+v)`.

- **The face limiter's 0.49 is the right number.** With `V0 = 1 m³`, `dt = 1 s` and an element draining out of both faces, the copied limiter lines give `V1 = 0.020` at LVF 0.49, `0.000` at 0.50 and `−0.200` at 0.60 (`engine/probe2_output.txt`).
- **The junction conservation fix works as the algebra says.** Three branches plus an overflow with a residual of 0.3 m³/s: after the copied fix lines the residual is `5.6e-16`, which is rounding.

### Observation (not a defect claim): the junction fix stops on a condition the algebra does not need

`lljunction_conservation_fix` crashes with `CODE ERROR unexpected junction condition` (`util_crashpoint(629784)`) when `Ain` and `Aout` are both below `ZeroValue%Area`:

```fortran
! junction_lowlevel.f90
if ((Ain < setting%ZeroValue%Area) .and. (Aout < setting%ZeroValue%Area)) then 
    !% degenerate condition 
    print *, 'CODE ERROR unexpected junction condition '
```

The divisor is `Ain + Aout + Astorage`, and `fix_storage_only` proves the fix is still exact with zero branch and overflow area, as long as `Astorage > 0`: the whole residual goes into storage. Whether a run can reach that state (a junction with a residual and every adjustable branch dry) is not shown.

## What this does not show

- **No floating point.** These are theorems about exact rationals. Rounding, overflow and IEEE special values sit outside Lean's `Rat`, which also defines `x/0 = 0`. Every theorem that divides carries an explicit nonzero hypothesis. The two places where Fortran divides by zero are stated as facts about the denominator and checked with gfortran.
- **Full runs are gfortran, single image.** SWMM5+ is built with gfortran and `-fcoarray=single` after the portability edits in `engine-run/port/PATCHES.md`, not with Intel `ifx` on several images. Findings 1, 2, 6, 7 and 8 still rest on Lean plus gfortran runs of the copied lines.
- **Kernels only.** The budget is proved for the flows the kernels write. Anything that rewrites a face flow between `rk2_store_conservative_fluxes` and the volume update would break the CC/JM match; the code was read for such writes (air entrapment only reads the conservative flux), not proved free of them. The junction drying fix, the velocity filter, the V-shaped adjustments and small-depth face fluxes still need their own theorems.
- **Limiter positivity needs both faces limited.** Faces next to junction branches and diagnostic elements are exempted (`face.f90` 1951-1957), so an element with such a face is not covered by `limited_volume_nonneg`.
- **Junction sign condition.** It is proved for conduit-adjacent branches, overflow, every monotone weir law and outlets (zero). Pumps cannot run in this commit. The contracted weir and the side orifice with tailwater above about 84% of the opening can violate it (finding 7, `probe6_output.txt`).
- **Weir monotonicity uses abstract laws.** `h^1.5` and `(1−r^1.5)^0.385` are real powers. The theorem holds for any crest law and submergence factor with the stated monotonicity, and those two properties of the real functions are standard, not proved here. The counterexamples avoid real powers by substitution (`h = t²`, `r = (99/100)²`) and raising to a power.
- **`R^{4/3}` is left abstract.** The Manning γ is proved non-negative for any positive `R^{4/3}`. Real powers are not modelled.

## Layout

```
Swmm5Plus/Defs.lean         transcriptions, each with its Fortran file and line
Swmm5Plus/Interp.lean       face interpolation and weights
Swmm5Plus/Continuity.lean   link and network conservation, RK2 order
Swmm5Plus/Momentum.lean     semi-implicit friction
Swmm5Plus/Slot.lean         Preissmann slot, finding 1
Swmm5Plus/Findings.lean     finding 2
Swmm5Plus/Limiter.lean      face flowrate limiter, no negative volume
Swmm5Plus/Junction.lean     junction head step and conservation fix
Swmm5Plus/Budget.lean       zero-volume clamp, whole-step budget
Swmm5Plus/Weir.lean         weir monotonicity, dQ/dH signs, counterexamples, finding 3
Swmm5Plus/DryingFix.lean    finding 5
Swmm5Plus/VShape.lean       V-shape filters
Swmm5Plus/Tables.lean       table lookup, finding 8
Swmm5Plus/Jump.lean         hydraulic jumps, outlets, zero-depth face clamp
Swmm5Plus/ControlRules.lean finding 10, control-rule action set-up
Swmm5Plus/Roadway.lean      finding 11, roadway weir
Swmm5Plus/Geometry.lean     cross-section geometry, findings 12, 13, 14
Swmm5Plus/TimeStep.lean     time-step control and boundary conditions, findings 15, 16, 18, 19
Swmm5Plus/Storage.lean      storage units and irregular channels, findings 21, 22
Swmm5Plus/AirInit.lean      air pockets and initial conditions, observation O9
Swmm5Plus/Culvert.lean      culvert inlet control and pump ramp-up
engine-run/                 gfortran build kit, probe build, traces from full runs
docs/                       running findings .docx, its data (findings.json) and builder
check_axioms.lean           #print axioms for all 206 theorems
engine/probe.f90            stage 1 Fortran lines, compiled with gfortran
engine/probe2.f90           stage 2: limiter and junction fix lines
engine/probe3.f90           stage 3: weir crest, contracted weir, side orifice, side-flow flap gate, drying fix
engine/probe4_aoverl.f90    stage 3: the uninitialised AoverL, compiled with -Wall
engine/probe5.f90           stage 4: transect lookup, compiled with -fcheck=bounds
engine/probe6.f90           stage 4: side orifice crown drop against tailwater
engine/probe*_output.txt    their output (probe4_compiler_output.txt for the warning)
```

## AI use

Claude (Anthropic, Opus 5.5) did this work at Bob Dickinson's request on 2026-12-09 to 2026-12-12, in ten stages, including building SWMM5+ with gfortran and the probe runs. Claude read the SWMM5+ source and chose the kernels. It wrote every Lean definition, theorem and proof, wrote and ran the gfortran probe, and drafted this README. Each proof is checked by the Lean kernel, which is the point of the exercise. The prose and the readings of the Fortran are Claude's and can be wrong in the usual ways. Bob is responsible for what is published.
