module

public import LineMirror.Triples

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open LineCensus LineBalance
variable {S T : Finset ℝ}

lemma count_eq {ι : Type} (A : Finset ι) (p : ι→Prop) [DecidablePred p] :
    (A.filter p).card = ∑ i∈A,if p i then (1:ℕ) else 0 := by
  rw [←Finset.sum_filter]
  simp

lemma transpose (S T : Finset ℝ) :
    joint S T=∑ g∈triples T T T,(choices S g.1 g.2.1 g.2.2).card := by
  unfold joint accepted
  simp only [count_eq]
  rw [Finset.sum_comm,triples,Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨a,b,c⟩ _
  rw [← count_eq]
  by_cases h : demanded a b c
  · rw [ite_eq_left h]
    rfl
  rw [ite_eq_right h]
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun m k=>h ⟨m,(Finset.mem_filter.mp k).2⟩

lemma support_lower (T : Finset ℝ) (q : ∀ x∈T,0<x) :
    T.card^2 ≤ (triples T T T).card := by
  have h:=full (m:=fun _=>1) (fun _=>one_pos) ⟨rfl,rfl⟩ T q
  rw [←h]
  apply Finset.card_le_card
  rintro ⟨a,b,c⟩ e
  obtain ⟨u,r⟩:=Finset.mem_filter.mp e
  exact Finset.mem_filter.mpr ⟨u,_,r⟩

lemma support_upper (p : ∀ x∈S,0<x) (q : ∀ y∈T,0<y) :
    joint S T ≤ (triples T T T).card * (2*S.card^2) := by
  rw [transpose]
  calc
    _ ≤ ∑ _g ∈ triples T T T,2*S.card^2 := by
      apply Finset.sum_le_sum
      rintro ⟨a,b,c⟩ k
      change (choices S a b c).card ≤ _
      by_cases e : a=c
      · subst c
        obtain ⟨h,u⟩:=Finset.mem_product.mp (Finset.mem_filter.mp k).1
        have b₀:= (Finset.mem_product.mp u).1
        apply (LineBalance.upper (q _ h) (q _ b₀) p).2.trans
        rw [two_mul,sq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
      exact (asym_upper p e).trans (by omega)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

/-- Both estimates hold with one absolute constant even when the two
menu sizes differ without bound. -/
theorem menu : ∃ K : ℕ, ∀ S T : Finset ℝ, (∀ x∈S,0<x) → (∀ y∈T,0<y) →
    T.card^2 ≤ (triples T T T).card ∧ (triples T T T).card ≤ K*T.card^2 ∧
    S.card^2*T.card^2 ≤ joint S T ∧ joint S T ≤ K*S.card^2*T.card^2 := by
  obtain ⟨L,h⟩:=distinct_lists
  refine ⟨8*L,fun S T p q=>⟨support_lower T q,?_,(total p q).1,?_⟩⟩
  · apply (h T T T q q).trans
    calc
      _ = 4*L*T.card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact (support_upper p q).trans ((Nat.mul_le_mul_right _ (h T T T q q)).trans
    (le_of_eq (by ring)))

#print axioms menu
#print axioms local_test
#print axioms progression
#print axioms rational_set

end

end LineMirror
