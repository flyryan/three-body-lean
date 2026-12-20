module

public import MassCount.Pairs

@[expose] public section
noncomputable section
namespace MassCount
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

variable {S : Finset ℝ}

theorem pairing (h : ∀ x∈S,0<x) :
    Set.MapsTo assign (patterns S) (possible S) := by
  rintro ⟨k,x,y⟩ a
  obtain ⟨hx,hy,-⟩:=in_patterns.mp a
  have w : ∀ i,assign (k,x,y) i ∈ S := by
    intro i
    refine Fin.cases hx (fun j=>?_) i
    simp only [assign,Fin.cons_succ]
    split <;> assumption
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr w,?_⟩
  apply turn (fun i=>h _ (w i)) (Equiv.swap 3 k.succ)
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl

theorem lower (S : Finset ℝ) (h : ∀ x∈S,0<x) :
    3*S.card^2-2*S.card ≤ (possible S).card := by
  rw [←count]
  exact Finset.card_le_card_of_injOn assign (pairing h) (injective S)

/-- Count mass lists supporting a genuine turning motion with four
distinct collinear limiting velocities, allowing arbitrary spacings. -/
theorem both : ∃ C : ℕ, ∀ S : Finset ℝ, (∀ x∈S,0<x) →
    3*S.card^2-2*S.card ≤ (possible S).card ∧ (possible S).card ≤ C*S.card^3 := by
  obtain ⟨C,h⟩:=sampling
  exact ⟨C,fun S s=>⟨lower S s,h S s⟩⟩

end MassCount
