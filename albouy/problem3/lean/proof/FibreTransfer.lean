import FibreDescend

/-! The full transfer to a prime height bound, phrased using
equations in the ambient field. -/
namespace Three.RealPhase.Fibre
noncomputable section
open ZPlane
variable {E : Type} [Field E] [CharZero E] {P : Body E} {B : Subfield E}
  {F : E → E} {φ : Phase →+* E}

structure Motion (P : Body E) (B : Subfield E) (F : E → E) : Prop where
  law : Law F
  base : ∀ b∈B, F b=0
  du : F (F P.x)= -P.fx
  dv : F (F P.r)= -P.fr
  angular : P.x*F P.y+P.r*F P.d=P.y*F P.x+P.d*F P.r
  energy : F P.x*F P.y+F P.r*F P.d=P.speed

omit [CharZero E] in
lemma Motion.toSolution (s : Motion P B F) (c : P.Constants B.toSubring) :
    (reduced c).Solution (enter P B).range
      (UV.atPair (hull P B).subtype (F P.x) (F P.r)) F := by
  refine ⟨s.law,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    rw [UV.at_c]
    exact s.base _ a.property
  · rw [UV.at_c,UV.at_u];rfl
  · rw [UV.at_c,UV.at_v];rfl
  · rw [UV.at_c,UV.at_u,Body.lift_fx,lift_reduced,s.du]
  · rw [UV.at_c,UV.at_v,Body.lift_fr,lift_reduced,s.dv]
  · simp only [UV.at_c,UV.at_u,UV.at_v];exact s.angular
  · rw [UV.at_u,UV.at_v,UV.at_c,UV.at_c,UV.at_c,Body.lift_speed,lift_reduced]
    exact s.energy

theorem ambient (h : Horizontal (RingHom.ker φ))
    (M : Parametric P B) (s : Motion P B F)
    (base : ∀ Z : E → E, Law Z → (Fixes φ Z ↔ (∀ a∈B, Z a=0) ∧
        Z P.x=0 ∧ Z P.r=0 ∧ Z P.y=0 ∧ Z P.d=0))
    (rates : ∀ Z : E → E, Law Z → Fixes φ Z →
      ((∀ i, Z (φ (velocity i))=0) ↔
        Z (F P.x)=0 ∧ Z (F P.r)=0 ∧ Z (F P.y)=0 ∧ Z (F P.d)=0)) :
    (RingHom.ker φ).height ≤ 4 ∨ 6 ≤ (RingHom.ker φ).height := by
  apply transfer M.model (s.toSolution _) h
  · intro Z z
    simp only [UV.at_c]
    exact (base Z z).trans (M.fixed z).symm
  · intro Z z b
    simp only [UV.at_c,UV.at_u,UV.at_v]
    exact rates Z z b

end
end Three.RealPhase.Fibre
