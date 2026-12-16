module

public import ThreeBody.SpaceSturmSelect

/-! # Discard redundant filters and stop on empty sets -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

/-- Store the size along with a signed query. If all remaining roots
pass a test, keep the old query without increasing the cost. -/
structure Panel (p : Row) where
  ask : Ask p
  size : ℤ

namespace Panel
variable {p : Row}

def start (p : Row) : Panel p :=
  let q : Ask p := fun w => Row.ask p w.coeffs
  ⟨q,q 1⟩

def step (P : Panel p) (g : Gate p) : Panel p :=
  let q := cut P.ask g
  let n := q 1
  if n=P.size then P else ⟨q,n⟩

def sweep (P : Panel p) : List (Gate p) → Panel p
  | [] => P
  | g::gs => if P.size=0 then P else (P.step g).sweep gs

structure Good (P : Panel p) (S : Finset ℝ) : Prop where
  sub : S ⊆ Row.zeros p
  signed : Correct P.ask S
  count : P.size = (S.card:ℤ)

lemma start_ok (p : Row) : Good (start p) (Row.zeros p) := by
  have h : Correct (start p).ask (Row.zeros p) := fun z => Row.ask_ok p z.coeffs
  exact ⟨Finset.Subset.refl _,h,h.one⟩

variable {P : Panel p} {S : Finset ℝ}

lemma Good.step_ok (h : Good P S) (g : Gate p) [DecidablePred g.holds] :
    Good (P.step g) (S.filter g.holds) := by
  have hq := h.signed.cut_ok h.sub g
  dsimp only [step]
  split
  · rename_i he
    rw [hq.one,h.count] at he
    have ha : (S.filter g.holds).card = S.card := by exact_mod_cast he
    rw [Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ha.ge]
    exact h
  exact ⟨(Finset.filter_subset _ _).trans h.sub,hq,hq.one⟩

theorem Good.any (h : Good P S) :
    0<P.size ↔ ∃ x, x∈S := by
  rw [h.count,Int.natCast_pos,Finset.card_pos]
  rfl

theorem Good.sweep_ok (h : Good P S) (gs : List (Gate p)) :
    ∃ U, Good (P.sweep gs) U ∧ ∀ x, x∈U ↔ x∈S ∧ ∀ g∈gs, g.holds x := by
  classical
  induction gs generalizing P S with
  | nil => exact ⟨S,h,by simp⟩
  | cons g gs ih =>
    rw [sweep]
    split
    · rename_i he
      have h₀ : S=∅ := Finset.card_eq_zero.mp (by have := h.count; omega)
      exact ⟨S,h,by simp [h₀]⟩
    obtain ⟨U,hU,hm⟩ := ih (h.step_ok g)
    exact ⟨U,hU,by simp [hm,and_assoc]⟩

theorem Good.pass (h : Good P S) (gs : List (Gate p)) :
    0<(P.sweep gs).size ↔ ∃ x ∈ S, ∀ g∈gs, g.holds x := by
  obtain ⟨_,ha,hm⟩ := h.sweep_ok gs
  exact ha.any.trans (exists_congr hm)

end Panel

end ThreeBody.Space.RootSigns
