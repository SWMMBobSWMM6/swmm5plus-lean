/-!
# Finding: the last control rule's action is stored one link too far

`control_init_action_points` (control_hydraulics.f90 699-715) fills the action-location array by
calling the EPA-SWMM API until it reports no more actions:
```fortran
do while (success == 1)
    isThen = 1
    call interface_controls_get_action_data (location (kIdx), attribute(kIdx), &
        thisActionLevel, rr, success,isThen)
    if ((success) .and. (rr < nRules-1)) kIdx = kIdx +1
end do
```
and the interface (interface.f90 789-793) shifts every non-null location from EPA's 0-based index:
```fortran
if (location  == -1 ) location  = nullValueI
...
if (location .ne. nullvalueI) location = location + 1
```
The C routine writes `location` only when it finds an action. For every rule but the last, `kIdx`
moves on after a success, so the closing (failed) call lands on a fresh, null slot. For the LAST
rule `kIdx` does not move, so the failed call hits the slot just written, and the interface adds 1
a second time. Also, any second action of the last rule overwrites the first.

* `last_rule_off_by_one`: one rule, one action on EPA link `a` (0-based) is stored as `a + 2`
  instead of `a + 1`.
* `two_rules`: with two rules the first is right and the second (last) is off by one.
* `last_rule_two_actions`: the last rule's first action is lost and its second is off by one.
* `fixed_interface`: shifting only when the call succeeds stores `a + 1`.

Engine check: one rule `THEN WEIR 90010 SETTING = 0.5` on a 10-link model (weir is EPA link 9,
SWMM5+ link 10) stops at start-up with `action point 11` / `CODE ERROR action point does not match
link indexes`. When the shifted index is a real link, the setting goes to the wrong link with no error.
-/
namespace Swmm5Plus

/-- EPA `controls_get_action_data`: the action at `lvl` (writes the slot) or failure (no write). -/
def epaAction (acts : List Int) (lvl : Nat) (slot : Option Int) : Bool × Option Int :=
  match acts[lvl]? with
  | some a => (true, some a)
  | none => (false, slot)

/-- The interface's shift, as coded (every non-null value) or fixed (only on success). -/
def shift (fixed : Bool) (succ : Bool) : Option Int → Option Int
  | some x => if fixed && !succ then some x else some (x + 1)
  | none => none

def setSlot (st : Nat → Option Int) (k : Nat) (v : Option Int) : Nat → Option Int :=
  fun j => if j = k then v else st j

/-- One rule's `do while (success == 1)` loop, with `fuel` bounding the calls. -/
def ruleLoop (fixed isLast : Bool) (acts : List Int) : Nat → Nat → (Nat → Option Int) → Nat → (Nat → Option Int) × Nat
  | 0, _, st, k => (st, k)
  | fuel + 1, lvl, st, k =>
    let (succ, s) := epaAction acts lvl (st k)
    let st' := setSlot st k (shift fixed succ s)
    if succ then ruleLoop fixed isLast acts fuel (lvl + 1) st' (if isLast then k else k + 1)
    else (st', k)

/-- All rules in order (`do rr = 0, nRules-1`), slots initialised to null. -/
def fillActions (fixed : Bool) (rules : List (List Int)) : Nat → Option Int :=
  let rec go : List (List Int) → (Nat → Option Int) → Nat → (Nat → Option Int)
    | [], st, _ => st
    | [r], st, k => (ruleLoop fixed true r 10 0 st k).1
    | r :: rs, st, k => let (st', k') := ruleLoop fixed false r 10 0 st k; go rs st' k'
  go rules (fun _ => none) 0

theorem last_rule_off_by_one (a : Int) : fillActions false [[a]] 0 = some (a + 2) := by
  simp [fillActions, fillActions.go, ruleLoop, epaAction, shift, setSlot]; grind

theorem fixed_interface (a : Int) : fillActions true [[a]] 0 = some (a + 1) := by
  simp [fillActions, fillActions.go, ruleLoop, epaAction, shift, setSlot]

/-- The engine-check model: weir is EPA link 9; stored 11, but SWMM5+ has links 1..10. -/
theorem weir_case : fillActions false [[9]] 0 = some 11 := by decide

theorem two_rules : fillActions false [[3], [7]] 0 = some 4 ∧ fillActions false [[3], [7]] 1 = some 9 := by
  decide

theorem last_rule_two_actions : fillActions false [[3, 7]] 0 = some 9 ∧ fillActions false [[3, 7]] 1 = none := by
  decide

end Swmm5Plus
