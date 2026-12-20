import AngularGapDichotomy

/-! Reduction to the planar position field with any angular momentum. -/
namespace Three.AngularGap
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV Charted
variable {E : Type} [Field E] [CharZero E] {P : Body E} {B : Subfield E} {F : E → E}


open RealPhase.Fibre

structure Planar (P : Body E) (B : Subfield E) (F : E → E) : Prop where
  law : Law F
  base : ∀ b∈B, F b=0
  du : F (F P.x)= -P.fx
  dv : F (F P.r)= -P.fr
  angular : P.x*F P.y+P.r*F P.d-(P.y*F P.x+P.d*F P.r)∈B
  energy : F P.x*F P.y+F P.r*F P.d=P.speed

omit [CharZero E] in
lemma Planar.flight (s : Planar P B F) (c : P.Constants B.toSubring) :
    ∃ w, Flight (reduced c) (enter P B).range w
      (UV.atPair (hull P B).subtype (F P.x) (F P.r)) F := by
  let a : B := ⟨_,s.angular⟩
  refine ⟨enter P B a,s.law,⟨a,rfl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    rw [UV.at_c]
    exact s.base _ b.property
  · rw [UV.at_c,UV.at_u];rfl
  · rw [UV.at_c,UV.at_v];rfl
  · rw [UV.at_c,UV.at_u,Body.lift_fx,lift_reduced,s.du]
  · rw [UV.at_c,UV.at_v,Body.lift_fr,lift_reduced,s.dv]
  · simp only [UV.at_c,UV.at_u,UV.at_v]
    change P.x*F P.y+P.r*F P.d=P.y*F P.x+P.d*F P.r+
      (P.x*F P.y+P.r*F P.d-(P.y*F P.x+P.d*F P.r))
    ring
  · rw [UV.at_u,UV.at_v,UV.at_c,UV.at_c,UV.at_c,Body.lift_speed,lift_reduced]
    exact s.energy

def Holds (P : Body E) (B : Subfield E) (Z : E → E) : Prop :=
  (∀ a∈B, Z a=0) ∧ Z P.x=0 ∧ Z P.r=0 ∧ Z P.y=0 ∧ Z P.d=0

theorem alternative (s : Planar P B F) (M : Parametric P B) :
    (∀ u v : E, ∃ Z, Law Z ∧ Holds P B Z ∧ Z (F P.x)=u ∧ Z (F P.r)=v) ∨
    ∀ Z : E → E, Law Z → Holds P B Z →
      Z (F P.x)=0 ∧ Z (F P.r)=0 ∧ Z (F P.y)=0 ∧ Z (F P.d)=0 := by
  obtain ⟨_,r⟩ := s.flight M.toConstants
  rcases r.velocities M.model with h|h
  · left
    intro u v
    obtain ⟨Z,z,g,x,y⟩ := independent_changes h u v
    simp only [UV.at_c,UV.at_u,UV.at_v] at g x y
    exact ⟨Z,z,(M.fixed z).mp g,x,y⟩
  right
  intro Z z g
  simp only [UV.at_c,UV.at_u,UV.at_v] at h
  exact h Z z ((M.fixed z).mpr g)

end
end Three.AngularGap
