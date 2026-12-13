module

public import ThreeBody.SpaceNewtonSwiftVerify
public import ThreeBody.SpaceNewtonEventSplit

/-! # Single-pass verification with one live trajectory panel. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Scan
open Enclosures (Problem)

variable {P₀ : Problem} {h₀ : P₀.Valid} {L : Law} {γ T eQ eV : ℚ} {g : Panel}
  {b B₁ : Box} {gs : List Panel} {ms ns : List Report} {r : ℚ}
  {cuts : Fin (ms.length+1) → ℚ}

/-- This record contains the propagated endpoint, the unconsumed labels
and the remaining safe times. It holds no trajectory polynomials. -/
structure State where
  box : Box
  pending : List Report
  times : List ℚ

def start (P : Problem) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ) : State :=
  ⟨origin P,ms,List.ofFn cuts⟩

def consume (b : Box) (g : Panel) (ms : List Report) : Option (List Report) :=
  if noVisit g then some ms
  else match ms with
    | [] => none
    | m::more => if single b g m then some more else none

def skip (t : ℚ) (g : Panel) (r : ℚ) :=
  decide (t ≤ r ∧ r ≤ t + g.span ∧ 3/5 ≤ g.gap)

def step (L : Law) (γ : ℚ) (s : State) (g : Panel) : Option State :=
  if 0 < g.span ∧ γ ≤ g.gap ∧ Swift.check L s.box g = true then do
    let ns ← consume s.box g s.pending
    return ⟨g.after s.box,ns,s.times.filter (fun r => !skip s.box.time g r)⟩
  else none

def finish (P : Problem) (T γ eQ eV : ℚ) (ms : List Report)
    (cuts : Fin (ms.length+1) → ℚ) (s : State) : Option Box :=
  if P.Valid ∧ 0 < γ ∧ 0 < T ∧ s.pending = [] ∧ s.times = [] ∧
      cuts 0 = 0 ∧ cuts (Fin.last ms.length) = T ∧
      (∀ i : Fin ms.length, cuts i.castSucc ≤ (ms.get i).left ∧
        (ms.get i).right ≤ cuts i.succ) ∧
      s.box.time = T ∧ s.box.eq < eQ ∧ s.box.ev < eV
    then some s.box else none

def accept (P : Problem) (T γ eQ eV : ℚ) (ms : List Report)
    (cuts : Fin (ms.length+1) → ℚ) (gs : List Panel) : Option Box := do
  let s ← gs.foldlM (step (laws P) γ) (start P ms cuts)
  finish P T γ eQ eV ms cuts s

lemma consume_ok (hh : 0 < g.span) (hn : consume b g ms = some ns)
    (hc : count (g.after b) gs ns = true) : count b (g::gs) ms = true := by
  rw [count.eq_def]
  dsimp only
  rw [ite_eq_left hh]
  unfold consume at hn
  split at hn
  next he =>
    cases hn
    rwa [ite_eq_left he]
  next he =>
    rw [ite_eq_right he]
    cases ms with
    | nil => contradiction
    | cons m more =>
      change (if single b g m then some more else none) = some ns at hn
      split at hn
      next hs =>
        cases hn
        exact (Bool.and_eq_true _ _).mpr ⟨hs,hc⟩
      contradiction

end Scan

end Newton

end ThreeBody.Space
