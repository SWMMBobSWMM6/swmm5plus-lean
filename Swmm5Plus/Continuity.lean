import Swmm5Plus.Defs
/-!
# Continuity: the face fluxes cancel, and `crk2 = [0.5, 1.0]` is second-order

SWMM5+ is a finite-volume scheme: every face carries ONE flowrate, read by the element on
each side (`fQ(iup)` and `fQ(idn)` in rk2_lowlevel.f90 63). This file proves what that buys.

* **Link (chain of elements).** Summed over a link, the net flowrates telescope to
  `Q(first face) − Q(last face) + Σ lateral` (`chain_netQ`), so one RK stage changes the link
  volume by exactly `crk·dt·(Qin − Qout + Σ lateral)` (`chain_volume_stage`).
* **Any network.** For elements with any lists of inflow and outflow faces (a junction main
  element sums its branch faces with `branchsign`, junction_lowlevel.f90 3093-3096), the total
  net flowrate is `Σ_f Q_f · (times f is an inflow face − times f is an outflow face)`
  (`network_netQ`). A face shared by one upstream and one downstream element drops out;
  a network with no boundary faces has total net flowrate exactly zero (`closed_network_zero`).
* **RK2.** The two stages with `crk = 1/2` then `1` are the explicit midpoint rule. For a
  linear source it reproduces the Taylor series through `dt²` exactly (`rk2_second_order`).

These are statements about exact arithmetic. Anything that rewrites a flow or volume
outside these two lines (flowrate limiters, small/zero-depth fixes, junction drying fix,
overflow and ponding) is outside the theorem and would have to be checked on its own.
-/
namespace Swmm5Plus

/-! ## Sums -/

def sumN (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumN f n + f n

def lsum : List Rat → Rat
  | [] => 0
  | x :: xs => x + lsum xs

/-! ## A link: elements `0..n-1`, element `i` between faces `i` (up) and `i+1` (down) -/

theorem chain_netQ (q lat : Nat → Rat) (n : Nat) :
    sumN (fun i => netQ (q i) (q (i + 1)) (lat i)) n = q 0 - q n + sumN lat n := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN] at *; rw [ih]; unfold netQ; grind

theorem chain_volStep (crk dt : Rat) (V0 S : Nat → Rat) (n : Nat) :
    sumN (fun i => volStep crk dt (V0 i) (S i)) n = sumN V0 n + crk * dt * sumN S n := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih => simp only [sumN] at *; rw [ih]; unfold volStep; grind

/-- One RK stage on a link: total volume changes by `crk·dt·(Qin − Qout + Σ lateral)`. -/
theorem chain_volume_stage (crk dt : Rat) (V0 q lat : Nat → Rat) (n : Nat) :
    sumN (fun i => volStep crk dt (V0 i) (netQ (q i) (q (i + 1)) (lat i))) n
      = sumN V0 n + crk * dt * (q 0 - q n + sumN lat n) := by
  rw [chain_volStep crk dt V0 (fun i => netQ (q i) (q (i + 1)) (lat i)) n, chain_netQ]

theorem sumN_zero (n : Nat) : sumN (fun _ => (0 : Rat)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumN]; rw [ih]; grind

/-- A link with no lateral inflow and equal end flows holds its volume exactly. -/
theorem chain_steady (crk dt : Rat) (V0 q : Nat → Rat) (n : Nat) (h : q 0 = q n) :
    sumN (fun i => volStep crk dt (V0 i) (netQ (q i) (q (i + 1)) 0)) n = sumN V0 n := by
  rw [chain_volume_stage crk dt V0 q (fun _ => 0) n, sumN_zero, h]; grind

/-! ## Any network -/

/-- Sum of face flows over a list of face indices. -/
def flowSum (q : Nat → Rat) (fs : List Nat) : Rat := lsum (fs.map q)

/-- Net flowrate of an element with inflow faces `e.1` and outflow faces `e.2`. -/
def elemNet (q : Nat → Rat) (e : List Nat × List Nat) : Rat := flowSum q e.1 - flowSum q e.2

def totalNet (q : Nat → Rat) (E : List (List Nat × List Nat)) : Rat := lsum (E.map (elemNet q))

/-- How many times face `f` is listed as an inflow (resp. outflow) face across the network. -/
def inCount (f : Nat) : List (List Nat × List Nat) → Nat
  | [] => 0
  | e :: es => e.1.count f + inCount f es
def outCount (f : Nat) : List (List Nat × List Nat) → Nat
  | [] => 0
  | e :: es => e.2.count f + outCount f es

theorem lsum_map_add (F : List Nat) (a b : Nat → Rat) :
    lsum (F.map fun f => a f + b f) = lsum (F.map a) + lsum (F.map b) := by
  induction F with
  | nil => simp only [List.map, lsum]; grind
  | cons x xs ih => simp only [List.map, lsum]; rw [ih]; grind

theorem lsum_map_sub (F : List Nat) (a b : Nat → Rat) :
    lsum (F.map fun f => a f - b f) = lsum (F.map a) - lsum (F.map b) := by
  induction F with
  | nil => simp only [List.map, lsum]; grind
  | cons x xs ih => simp only [List.map, lsum]; rw [ih]; grind

theorem lsum_map_zero (F : List Nat) : lsum (F.map fun _ => (0 : Rat)) = 0 := by
  induction F with
  | nil => simp only [List.map, lsum]
  | cons x xs ih => simp only [List.map, lsum]; rw [ih]; grind

/-- Picking one face out of a duplicate-free face list. -/
theorem lsum_indicator (q : Nat → Rat) (g : Nat) (F : List Nat) (hnd : F.Nodup) (hg : g ∈ F) :
    lsum (F.map fun f => q f * (if g = f then 1 else 0)) = q g := by
  induction F with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [List.map, lsum]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hx : g = x
    · subst hx
      have hz : lsum (xs.map fun f => q f * (if g = f then 1 else 0)) = 0 := by
        have : (xs.map fun f => q f * (if g = f then (1 : Rat) else 0))
             = xs.map (fun _ => (0 : Rat)) := by
          apply List.map_congr_left
          intro f hf
          have : g ≠ f := fun e => hnd'.1 (e ▸ hf)
          simp [this]
        rw [this, lsum_map_zero]
      rw [hz]; grind
    · have hg' : g ∈ xs := by
        rcases List.mem_cons.mp hg with h | h
        · exact absurd h hx
        · exact h
      rw [ih hnd'.2 hg']; simp [hx]; grind

/-- A list of face flows, rewritten as a sum over all faces with multiplicities. -/
theorem flowSum_counts (q : Nat → Rat) (F : List Nat) (hnd : F.Nodup) :
    ∀ fs : List Nat, (∀ f ∈ fs, f ∈ F) →
      flowSum q fs = lsum (F.map fun f => q f * (fs.count f : Rat)) := by
  intro fs
  induction fs with
  | nil =>
    intro _
    have : (F.map fun f => q f * (([] : List Nat).count f : Rat)) = F.map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left; intro f _; simp
    rw [this, lsum_map_zero]; simp [flowSum, lsum]
  | cons g gs ih =>
    intro hsub
    have hg : g ∈ F := hsub g (List.mem_cons_self ..)
    have hgs : ∀ f ∈ gs, f ∈ F := fun f hf => hsub f (List.mem_cons_of_mem _ hf)
    have e1 : flowSum q (g :: gs) = q g + flowSum q gs := by simp [flowSum, lsum]
    rw [e1, ih hgs]
    have e2 : (F.map fun f => q f * ((g :: gs).count f : Rat))
            = F.map (fun f => q f * (gs.count f : Rat) + q f * (if g = f then 1 else 0)) := by
      apply List.map_congr_left
      intro f _
      rw [List.count_cons]
      by_cases h : g = f
      · subst h; simp; grind
      · have : (g == f) = false := by simp [h]
        simp [this, h]; grind
    rw [e2, lsum_map_add, lsum_indicator q g F hnd hg]; grind

/-- **Network conservation.** Total net flowrate = Σ over faces of
`Q_f · (inflow multiplicity − outflow multiplicity)`. -/
theorem network_netQ (q : Nat → Rat) (F : List Nat) (hnd : F.Nodup) :
    ∀ E : List (List Nat × List Nat), (∀ e ∈ E, ∀ f ∈ e.1 ++ e.2, f ∈ F) →
      totalNet q E = lsum (F.map fun f => q f * ((inCount f E : Rat) - (outCount f E : Rat))) := by
  intro E
  induction E with
  | nil =>
    intro _
    simp only [totalNet, List.map, lsum, inCount, outCount]
    have : (F.map fun f => q f * (((0 : Nat) : Rat) - ((0 : Nat) : Rat)))
         = F.map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left; intro f _; simp; grind
    rw [this, lsum_map_zero]
  | cons e es ih =>
    intro hsub
    have he := hsub e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, ∀ f ∈ e'.1 ++ e'.2, f ∈ F := fun e' h => hsub e' (List.mem_cons_of_mem _ h)
    have h1 : ∀ f ∈ e.1, f ∈ F := fun f hf => he f (List.mem_append_left _ hf)
    have h2 : ∀ f ∈ e.2, f ∈ F := fun f hf => he f (List.mem_append_right _ hf)
    have t1 : totalNet q (e :: es) = elemNet q e + totalNet q es := by simp [totalNet, lsum]
    rw [t1, ih hes]
    unfold elemNet
    rw [flowSum_counts q F hnd e.1 h1, flowSum_counts q F hnd e.2 h2]
    have e3 : (F.map fun f => q f * ((inCount f (e :: es) : Rat) - (outCount f (e :: es) : Rat)))
        = F.map (fun f => (q f * (e.1.count f : Rat) - q f * (e.2.count f : Rat))
                          + q f * ((inCount f es : Rat) - (outCount f es : Rat))) := by
      apply List.map_congr_left; intro f _
      simp only [inCount, outCount]; push_cast; grind
    rw [e3, lsum_map_add, lsum_map_sub]

/-- A network with no boundary faces (every face is an inflow face exactly as often as it is
an outflow face) has total net flowrate exactly zero: SWMM5+ cannot create or destroy water
at an interior face. -/
theorem closed_network_zero (q : Nat → Rat) (F : List Nat) (hnd : F.Nodup)
    (E : List (List Nat × List Nat)) (hsub : ∀ e ∈ E, ∀ f ∈ e.1 ++ e.2, f ∈ F)
    (hbal : ∀ f ∈ F, inCount f E = outCount f E) :
    totalNet q E = 0 := by
  rw [network_netQ q F hnd E hsub]
  have : (F.map fun f => q f * ((inCount f E : Rat) - (outCount f E : Rat)))
       = F.map (fun _ => (0 : Rat)) := by
    apply List.map_congr_left; intro f hf; rw [hbal f hf]; grind
  rw [this, lsum_map_zero]

/-- A worked example: a junction main element fed by two links and drained by one.
Faces 0,1 feed links A,B; faces 2,3 are their outlets into the junction; face 4 leaves the
junction into link C, which drains through face 5. Interior faces 2,3,4 cancel. -/
example (q : Nat → Rat) :
    totalNet q [([0], [2]), ([1], [3]), ([2, 3], [4]), ([4], [5])] = q 0 + q 1 - q 5 := by
  simp [totalNet, elemNet, flowSum, lsum]; grind

/-! ## RK2 is the explicit midpoint rule -/

/-- Two SWMM5+ RK stages for a linear source `S(V) = a + b·V`:
stage 1 `Vh = V0 + crk(1)·dt·S(V0)`, stage 2 `V1 = V0 + crk(2)·dt·S(Vh)`.
The result is the Taylor expansion of the exact solution through `dt²`:
`V0 + dt·V' + dt²/2·V''` with `V' = a + b·V0`, `V'' = b·V'`. -/
theorem rk2_second_order (a b V0 dt : Rat) :
    volStep crk2 dt V0 (a + b * volStep crk1 dt V0 (a + b * V0))
      = V0 + dt * (a + b * V0) + dt * dt / 2 * (b * (a + b * V0)) := by
  unfold volStep crk1 crk2; grind

/-- Both RK stages conserve on a link, so the full step does too, with the boundary flux
taken at the half step. -/
theorem chain_rk2_step (dt : Rat) (V0 qh lath : Nat → Rat) (n : Nat) :
    sumN (fun i => volStep crk2 dt (V0 i) (netQ (qh i) (qh (i + 1)) (lath i))) n
      = sumN V0 n + dt * (qh 0 - qh n + sumN lath n) := by
  rw [chain_volume_stage]; unfold crk2; grind

end Swmm5Plus
