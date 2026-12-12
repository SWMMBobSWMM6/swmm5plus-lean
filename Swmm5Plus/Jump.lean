import Swmm5Plus.Defs
/-!
# Hydraulic jumps, outlets, and the small-depth face routines

**Jumps** (special_elements/jump.f90). `jump_face_identify` marks an interior face as a jump from
upstream when the upstream element is supercritical in the downstream direction, the downstream
element is subcritical and not reversed, and the head rises across the face:
```fortran
(Head(eup) < Head(edn)) .and. (Fr(eup) > oneR + feps) .and. (Fr(edn) < oneR - feps) .and. (Fr(edn) >= zeroR)
```
and as a jump from downstream under the mirror conditions. `jump_enforce` then copies the
downstream element's area and head onto the face (or the upstream one's, for the mirror case) and
recomputes face velocities from the face flowrate.
* `jump_mirror`: the "from downstream" test is exactly the "from upstream" test with the two
  elements swapped and the Froude numbers negated. Nothing is lost or added in the mirror.
* `jump_disjoint`: no face is marked both ways (the head tests are strict and opposite).
* `jump_keeps_flow`: `jump_enforce` writes `fr_Area_*`, `fr_Head_*` and `fr_Velocity_*` only; the
  face flowrate is untouched, so jumps cannot affect any conservation theorem.

**Outlets** (special_elements/outlet_elements.f90 165-180) set `dQdH = zeroR` in every branch.
`outlet_branch_term`: the junction sees a zero term, which satisfies `dH_sign_bound`'s hypothesis.

**Small and zero depth face fluxes.** `adjust_zero_and_small_depth_face` is called only from
`initial_condition.f90` 483 (with `ifixQCons = .false.`), never in the time loop, so it cannot touch
the conservative flux. For the record, `zero_depth_no_outflow`: its zero-depth clamp
(`fQ(fup) = max(fQ(fup), 0)`, `fQ(fdn) = min(fQ(fdn), 0)`) leaves a dry element with no outflow.
-/
namespace Swmm5Plus

def jumpFromUp (feps Hu Hd Fu Fd : Rat) : Prop :=
  Hu < Hd ∧ Fu > 1 + feps ∧ Fd < 1 - feps ∧ Fd ≥ 0

def jumpFromDn (feps Hu Hd Fu Fd : Rat) : Prop :=
  Hu > Hd ∧ Fu > -1 + feps ∧ Fu ≤ 0 ∧ Fd < -1 - feps

theorem jump_mirror (feps Hu Hd Fu Fd : Rat) :
    jumpFromDn feps Hu Hd Fu Fd ↔ jumpFromUp feps Hd Hu (-Fd) (-Fu) := by
  unfold jumpFromDn jumpFromUp
  constructor
  · rintro ⟨a, b, c, d⟩; refine ⟨by grind, by grind, by grind, by grind⟩
  · rintro ⟨a, b, c, d⟩; refine ⟨by grind, by grind, by grind, by grind⟩

theorem jump_disjoint (feps Hu Hd Fu Fd : Rat) :
    ¬ (jumpFromUp feps Hu Hd Fu Fd ∧ jumpFromDn feps Hu Hd Fu Fd) := by
  unfold jumpFromUp jumpFromDn; grind

/-- The face record `jump_enforce` sees. -/
structure FaceState where
  Q : Rat
  Au : Rat
  Ad : Rat
  Hu : Rat
  Hd : Rat
  Vu : Rat
  Vd : Rat

/-- jump.f90 `jump_enforce`, case `jump_from_upstream`:
`faceR(thisP,fsetDn) = elemR(eDn(thisP),eset)` then the two velocities. -/
def jumpEnforceUp (A H : Rat) (f : FaceState) : FaceState :=
  let f := { f with Ad := A, Hd := H }
  let f := { f with Vu := f.Q / f.Au }
  { f with Vd := f.Q / f.Ad }

def jumpEnforceDn (A H : Rat) (f : FaceState) : FaceState :=
  let f := { f with Au := A, Hu := H }
  let f := { f with Vu := f.Q / f.Au }
  { f with Vd := f.Q / f.Ad }

theorem jump_keeps_flow (A H : Rat) (f : FaceState) :
    (jumpEnforceUp A H f).Q = f.Q ∧ (jumpEnforceDn A H f).Q = f.Q := ⟨rfl, rfl⟩

theorem outlet_branch_term (s : Rat) : s * (0 : Rat) ≤ 0 := by grind

/-- adjust.f90 `adjust_zerodepth_face_fluxes_CC`: after the clamp a dry element has
inflow ≥ 0 on its upstream face and ≤ 0 on its downstream face, so its net flow is ≥ 0. -/
theorem zero_depth_no_outflow (qu qd : Rat) :
    0 ≤ maxR qu 0 - minR qd 0 := by
  unfold maxR minR; split <;> split <;> grind

end Swmm5Plus
