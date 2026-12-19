import UmbilicScalar

/-! Plane or sphere equations on a differential surface. The constant
parameters are fixed by every derivation over the base field. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {c : ℝ →+* E} {x n v w a : V E} {b : E}
  {F Z D : E → E}

structure Affine (c : ℝ →+* E) (x n a : V E) (b : E) : Prop where
  vector : Fixed c a
  factor : Rigid c b
  normal : n=a+b • x
  unit : n ⋆₃ n=1
  tangent : ∀ D, Delta c D → n ⋆₃ (D ∘ x)=0

namespace Affine
variable (p : Affine c x n a b)
include p

lemma parallel (d : Delta c D) : D ∘ n=b • (D ∘ x) := by
  rw [p.normal,dif_add d.law,p.vector D d,dif_const_smul d.law (p.factor D d),zero_add]

lemma slope (d : Delta c D) : D (a ⋆₃ x)= -(b*(x ⋆₃ (D ∘ x))) := by
  have k := p.tangent _ d
  rw [p.normal,add_dot,mul_dot] at k
  rw [dif_dot d.law,p.vector _ d,zero_dot,zero_add]
  exact eq_neg_of_add_eq_zero_left k

lemma intercept : Rigid c (2*(a ⋆₃ x)+b*(x ⋆₃ x)) := by
  intro D d
  rw [d.law.add,prodD d.law,prodD d.law,dif_two d.law,p.factor _ d,p.slope d,dif_sq d.law]
  ring

lemma equation :
    (b=0 ∧ a ⋆₃ a=1 ∧ Rigid c (a ⋆₃ x)) ∨
    (b≠0 ∧ (a+b • x) ⋆₃ (a+b • x)=1) := by
  by_cases k : b=0
  · have z : n=a := by rw [p.normal,k,zero_smul,add_zero]
    refine Or.inl ⟨k,by rw [←z,p.unit],?_⟩
    intro D d
    rw [p.slope d,k,zero_mul,neg_zero]
  exact Or.inr ⟨k,by rw [←p.normal,p.unit]⟩
end Affine

theorem Sheet.affine [CharZero E] (s : Sheet c F Z x v w n) (k : Z (n ⋆₃ (F ∘ v))=0) :
    ∃ a b, Affine c x n a b := by
  obtain ⟨b,g,h⟩ := s.scalar k
  refine ⟨n-b • x,b,?_,g,by rw [sub_add_cancel],s.unit,s.tangent⟩
  intro D d
  rw [dif_sub d.law,h _ d,dif_const_smul d.law (g _ d),sub_self]

#print axioms Sheet.affine
end
end Three.Umbilic
