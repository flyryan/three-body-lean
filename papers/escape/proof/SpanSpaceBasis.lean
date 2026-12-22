import SpanSpaceNormal

/-! A supported state has a basis of at most two of its four columns, including the first edge. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


def supported (r : Snapshot) := ∃ n : V ℝ, n≠0 ∧ Frame.inPlane n r

lemma axis (a : supported r) (i : Fin 4) :
    Frame.inPlane (Shape.vectors r 0 ×₃ Shape.vectors r i) r := by
  obtain ⟨n,g,f⟩ := a
  have b := columns.mp f
  have j : n ×₃ (Shape.vectors r 0 ×₃ Shape.vectors r i)=0 := by
    rw [double_cross,dot_comm n,dot_comm n,b,b,zero_smul,zero_smul,sub_zero]
  obtain ⟨y,z⟩ := tilt_real g j
  rw [z]
  exact scaled f y

lemma basis (v : m.Valid r) (a : supported r) :
    ∃ i : Fin 4, ∀ z : V ℝ, (∀ n, Frame.inPlane n r → z ⋆₃ n=0) →
      ∃ x y : ℝ, z=x • Shape.vectors r 0 + y • Shape.vectors r i := by
  let u := Shape.vectors r 0
  have b : u≠0 := sub_ne_zero.mpr v.1.1.symm
  by_cases e : ∃ i : Fin 4, u ×₃ Shape.vectors r i≠0
  · obtain ⟨j,k⟩ := e
    exact ⟨j,fun _ w => Sphere.combo k (w _ (axis a j))⟩
  push Not at e
  have l (p : V ℝ) : Frame.inPlane (p ×₃ u) r := by
    apply columns.mpr
    intro i
    obtain ⟨c,t⟩ := tilt_real b (e i)
    rw [t,mul_dot,dot_comm,cross_dot_r,mul_zero]
  refine ⟨0,fun z w => ?_⟩
  have t : u ×₃ z=0 := by
    funext i
    change (u ×₃ z) i=0
    rw [←dot_unit (u ×₃ z) i,cycle_dot,←dot_cycle]
    exact w _ (l _)
  obtain ⟨c,f⟩ := tilt_real b t
  exact ⟨c,0,by rw [zero_smul,add_zero]; exact f⟩

end
end Three.SpanSpace
