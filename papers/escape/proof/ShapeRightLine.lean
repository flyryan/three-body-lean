import ShapeSingleFinal

/-! An ordinary collinear triangle cannot pass the right-angle test. -/
namespace Three.ShapeRight
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeSingle
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


lemma line (w : m.Valid r) (j : LineLaunch.test m r) (t : Edge) :
    ¬ShapeSingle.relation t 1 1 r := by
  obtain ⟨a,q⟩:=(LineLaunch.test_iff w).mp j
  have x:=length_pos w .x
  have y:=length_pos w .y
  have z:=length_pos w .z
  rw [RatioLaunch.distance q.pos .y] at y
  rw [RatioLaunch.distance q.pos .z] at z
  have a₁:a≠0:=fun k=>by simp [k,RatioLaunch.factor] at y
  have a₂:1+a≠0:=fun k=>by simp [k,RatioLaunch.factor] at z
  intro h
  unfold ShapeSingle.relation at h
  rw [RatioLaunch.distance q.pos (Axial.left t),RatioLaunch.distance q.pos (Axial.right t),
    RatioLaunch.distance q.pos t,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs,one_mul,one_mul,
    ←add_mul] at h
  have e:=mul_right_cancel₀ (pow_ne_zero 2 x.ne') h
  cases t <;> simp only [Axial.right,Axial.left,RatioLaunch.factor] at e
  · apply mul_ne_zero a₁ a₂
    linear_combination e/2
  · apply a₂
    linear_combination e/2
  · apply a₁
    linear_combination -e/2

end
end Three.ShapeRight
