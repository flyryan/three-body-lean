module

public import LineBalance.Joint

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

/-- Joint count for four ordered masses and three ordered consecutive gaps.
The universal constant comes from the mass polynomial, with no coefficients
assumed known. -/
theorem combined : ∃ C : ℕ, ∀ S T : Finset ℝ, (∀ x∈S,0<x) → (∀ y∈T,0<y) →
    S.card^2*T.card^2 ≤ joint S T ∧
    joint S T ≤ S.card^2*T.card^2 + C*S.card^3*T.card := by
  obtain ⟨C,j⟩:=LineOpen.sampling
  refine ⟨C,fun S T p q=>?_⟩
  obtain ⟨b,k⟩:=total p q
  exact ⟨b,k.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (j S p)) _)⟩

/-- With the two menus of equal size the fourth power is optimal. -/
theorem seven : ∃ C : ℕ, ∀ S T : Finset ℝ, (∀ x∈S,0<x) → (∀ y∈T,0<y) →
    S.card=T.card → S.card^4 ≤ joint S T ∧ joint S T ≤ C*S.card^4 := by
  obtain ⟨C,j⟩:=combined
  refine ⟨C+1,fun S T p q e=>?_⟩
  obtain ⟨h,k⟩:=j S T p q
  rw [←e] at h k
  constructor
  · rw [show S.card^4=S.card^2*S.card^2 by ring]
    exact h
  apply le_trans k
  exact le_of_eq (by ring)

end LineBalance
