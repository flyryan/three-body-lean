import WindowContact

/-! Any finite collection of observations satisfies a common differential equation modulo the orbit ideal. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


def op (D : A → A) (a : Fin (n+1) → A) (f : A) := ∑ j, a j * D^[j.val] f

lemma equation (p : J.IsPrime) (D : A → A) (F : ι → A) (count : Fintype.card ι ≤ n) :
    ∃ (a : Fin (n+1) → A) (k : Fin (n+1)), a k ∉ J ∧
      (∀ j, k<j → a j=0) ∧ ∀ i, op D a (F i) ∈ J := by
  classical
  let := p
  let π := Ideal.Quotient.mk J
  let R (j : Fin (n+1)) (i : ι) := π (D^[j.val] (F i))
  have u : ¬LinearIndependent (A ⧸ J) R := by
    intro h
    have e := h.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at e
    omega
  obtain ⟨c,y,l,w⟩ := Fintype.not_linearIndependent_iff.mp u
  let W := Finset.univ.filter (fun j => c j≠0)
  have z : W.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
  obtain ⟨k,x,t⟩ := Finset.exists_max_image W id z
  choose b h using fun j => Ideal.Quotient.mk_surjective (I:=J) (c j)
  let a := fun j => if c j=0 then 0 else b j
  have v (j) : π (a j)=c j := by
    by_cases e : c j=0
    · rw [show a j=0 by simp [a,e],map_zero,e]
    rw [show a j=b j by simp [a,e]]
    exact h j
  refine ⟨a,k,?_,?_,?_⟩
  · intro b
    exact (Finset.mem_filter.mp x).2 ((v k).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr b))
  · intro j d
    have e : c j=0 := by
      by_contra o
      exact (not_le_of_gt d) (t j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩))
    simp [a,e]
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (op D a (F i))=0
  rw [op,map_sum]
  have r := congrFun y i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at r
  simp_rw [map_mul,v]
  exact r

end
end Three.Window
