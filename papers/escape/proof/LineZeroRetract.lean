import LineDilationFinal

/-! Push a derivation back to a subfield while retaining one nonzero value -/
namespace Three.LineZero
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals LineDilation Polynomial
variable {L T : Type*} [Field L] [Field T] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {i : L →+* T} {Y : T → T}


lemma restrict (i : L →+* T) (d : Law Y) (u : Y (i x) ≠ 0) :
    ∃ V : L → L, Law V ∧ (∀ y, Y (i y) = 0 → V y = 0) ∧ V x = 1 := by
  let : Algebra L T := i.toAlgebra
  obtain ⟨f,m⟩ := Module.Projective.exists_dual_eq_one L u
  have g (a : L) (v : T) : f (i a*v) = a*f v := by
    change f (a • v) = _
    rw [map_smul,smul_eq_mul]
  refine ⟨fun y => f (Y (i y)),?_,fun y e => by change f (Y (i y)) = 0; rw [e,map_zero],m⟩
  constructor
  · intro a b
    rw [map_add,d.add,map_add]
  intro a b
  rw [map_mul,prodD d,map_add,mul_comm (Y (i a)),g,g]
  simp only [RingHom.id_apply]
  ring

lemma descend (v : Mobile (i.comp j) (i x) (i z) (i p) (i q)) : Mobile j x z p q := by
  obtain ⟨Y,d,c,b,g,e⟩ := v
  rw [←map_div₀] at e
  obtain ⟨V,y,a,l⟩ := restrict i d e
  exact ⟨V,y,fun r => a _ (c r),a _ b,a _ g,by rw [l];exact one_ne_zero⟩

end
end Three.LineZero
