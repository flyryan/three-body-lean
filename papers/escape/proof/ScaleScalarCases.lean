import ScaleScalarBand

/-! Two mass lists, measured in ordinary centered coordinates, with exact side lengths and energy terms. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}
open ImpulseSpan

def first : Data := ⟨1,1,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def second : Data := ⟨2,3,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem mass_first : Mass A first := by
  constructor <;> simp [first]

theorem mass_second : Mass A second := by
  constructor <;> simp [second]

theorem side (u : ℝ) : RealPhase.dist (points u) .x = 6 := by
  rw [RealPhase.dist,qx,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
  norm_num [dot3]

theorem pair₁ : RealPhase.dist (points 1) .y = 5 ∧ RealPhase.dist (points 1) .z = 5 := by
  constructor
  · rw [RealPhase.dist,qy,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]
  · rw [RealPhase.dist,qz,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]

theorem pair₂ : RealPhase.dist (points 2) .y = 8 ∧ RealPhase.dist (points 2) .z = 10 := by
  constructor
  · rw [RealPhase.dist,qy,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]
  · rw [RealPhase.dist,qz,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]

theorem binding₁ : first.potential (first.body (points 1)) = 41/30 := by
  rw [potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,body_pair,
    side,pair₁.1,pair₁.2]
  norm_num [first]

theorem binding₂ : second.potential (second.body (points 2)) = 31/8 := by
  rw [potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,body_pair,
    side,pair₂.1,pair₂.2]
  norm_num [second]

theorem kinetic₁ : first.kinetic (first.body speeds) = 49/20 := by
  norm_num [kinetic,body,first,mass,vx,vy,dot3]

theorem kinetic₂ : second.kinetic (second.body speeds) = 403/80 := by
  norm_num [kinetic,body,second,mass,vx,vy,dot3]

end
end Three.ScaleScalar
