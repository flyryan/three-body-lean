import LineGapsSystem

/-! The order of the bodies fixes the signs of the two shape equations. -/
namespace Three.LineGaps
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {E : Type*} [Field E] [CharZero E] {a b c : ℝ} {k : ℝ →+* E}
  {x y u v J : E} {D : E → E}


omit [CharZero E] in
theorem system (m : Motion k D x y u v a b c) (j : J=x*v-y*u) (g : J≠0) :
    LineValue.System (shapeD D x J) x (J*u) (J^2/x)
      (LineBalance.first (k a) (k b) (k c) (y/x)) (turn (k a) (k b) (k c) (y/x)) := by
  have e : x*D J=turn (k a) (k b) (k c) (y/x) := by rw [j];exact area m
  refine ⟨m.nz,?_,?_,?_⟩
  · rw [ratio,shapeD,m.left]
    field_simp [m.nz]
  · rw [ratio,shapeD,shapeD,m.left,prodD m.law,←m.first,←e]
    field_simp [m.nz]
  · rw [shapeD,div_eq_mul_inv (J^2),prodD m.law,LineResidue.inv m.law m.nz,m.left,
      sq J,prodD m.law,←e]
    field_simp [m.nz]
    ring

theorem radial [IsAlgClosed E] (m : Motion k D x y u v a b c) (g : x*v-y*u≠0)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ W, Law W ∧ (∀ z, D z=0 → W z=0) ∧ W x=x ∧ W y=y := by
  let K := LineFlex.constants m.law
  let _ : IsAlgClosed K := closed m.law
  let i : ℝ →+* K := k.codRestrict K m.fixed
  let T := shapeD D x (x*v-y*u)
  have l : Law T := m.law.scale _
  have f (z : K) : T (K.subtype z)=0 := by
    have e : D (K.subtype z)=0 := z.property
    unfold T
    rw [shapeD,e,mul_zero]
  obtain ⟨W,r,t,h,p⟩ := LineSheet.radial (k:=i) ha hb hc l (step m g) f (system m rfl g)
  refine ⟨W,r,fun z e => t ⟨z,e⟩,p,?_⟩
  have e := prodD r (y/x) x
  rw [div_mul_cancel₀ _ m.nz,h,p,div_mul_cancel₀ _ m.nz,zero_mul,zero_add] at e
  exact e

end
end Three.LineGaps
