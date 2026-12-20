import TopGraph

/-! Clearing the denominators of a derivation on a quotient field
only requires its values on the twelve Cartesian coordinates.
A lift to the polynomial algebra need not kill the equation exactly. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K A E : Type} [Field K] [CommRing A] [Field E]

lemma charZero_into [CharZero K] (ψ : K →+* E) : CharZero E := ⟨by
  intro s n h
  have g : ψ (s:K)=ψ (n:K) := by rw [map_natCast,map_natCast,h]
  exact Nat.cast_injective (R:=K) (ψ.injective g)⟩

lemma cut_char [CharZero K] (π : Poly K →+* A) (j : A →+* E) : CharZero E :=
  charZero_into ((j.comp π).comp C)

namespace System
variable {R : Type} [Field R] [CharZero K] (M : System R K)
    [IsDomain A] [Algebra A E] [IsFractionRing A E]

theorem clear_over (π : Poly K →+* A) (sur : Function.Surjective π)
    {U : E → E} (u : Law U) (uc : ∀ a∈M.P.base, U (algebraMap A E (π (C a)))=0) :
    ∃ Y : Poly K → Poly K, M.Der Y ∧
      (∃ n, ∀ p, (Y p).totalDegree ≤ p.totalDegree+n) ∧
      ∃ b : A, b≠0 ∧ ∀ p, algebraMap A E (π (Y p))=
        algebraMap A E b*U (algebraMap A E (π p)) := by
  let j := algebraMap A E
  let ψ := j.comp π
  let t : Idx ⊕ Idx → E := U ∘ ψ ∘ Sum.elim M.P.pos X
  obtain ⟨b,nb,h⟩ := clear_many A t Finset.univ
  have all (i) : ∃ a, ψ a=j b*t i := by
    obtain ⟨x,e⟩ := h i (Finset.mem_univ _)
    obtain ⟨p,rfl⟩ := sur x
    exact ⟨p,e⟩
  choose q hq using fun i => (show ∃ a, ψ a=j b*U (ψ (M.P.pos i)) from all (Sum.inl i))
  choose v hv using fun i => (show ∃ a, ψ a=j b*U (ψ (X i)) from all (Sum.inr i))
  have y : M.Der (along M.D q v) :=
    ⟨along_law M.law q v,fun a ha => along_base M.law q v (M.dc a ha)⟩
  refine ⟨_,y,along_bound M.free M.dc q v,b,nb,?_⟩
  have z : Rule ψ (ψ ∘ along M.D q v) := y.law.post ψ
  have w : Rule ψ (fun p => j b * U (ψ p)) := (u.pre ψ).scale _
  have e : (ψ ∘ along M.D q v)=(fun p => j b * U (ψ p)) := by
    apply Rule.coordinates (P:=M.P) z w
    · intro a ha
      rw [Function.comp_apply,y.dc a ha,map_zero,show U (ψ (C a))=0 from uc _ ha,mul_zero]
    · intro i
      rw [Function.comp_apply,along_q M.free,hq]
    · intro i
      rw [Function.comp_apply,along_v M.dX,hv]
  exact congrFun e

theorem push_over (π : Poly K →+* A) (sur : Function.Surjective π)
    {U : E → E} (u : Law U) (uc : ∀ a∈M.P.base, U (algebraMap A E (π (C a)))=0) :
    ∃ Z : A → A, Law Z ∧
      (∃ n, ∀ p, ∃ q, π q=Z (π p) ∧ q.totalDegree ≤ p.totalDegree+n) ∧
      ∃ b : A, b≠0 ∧ ∀ x, algebraMap A E (Z x)=algebraMap A E b*U (algebraMap A E x) := by
  obtain ⟨Y,y,⟨n,le⟩,b,nb,k⟩ := M.clear_over π sur u uc
  have inj := IsFractionRing.injective A E
  obtain ⟨Z,z⟩ := project_law y.law π sur (by
    intro x e
    apply inj
    rw [k,e,map_zero,u.zero,mul_zero])
  refine ⟨Z,z.law,⟨n,fun p => ⟨Y p,(z.agree p).symm,le p⟩⟩,b,nb,?_⟩
  intro x
  obtain ⟨p,rfl⟩ := sur x
  rw [z.agree,k]

#print axioms push_over
end System
end
end Three
