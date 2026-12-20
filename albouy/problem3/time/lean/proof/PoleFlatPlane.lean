import PoleFlatShift

/-! Only the two inner vectors need projection. The transverse ray is already planar. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}


def onto (l : V ℝ) : V ℝ →L[ℝ] V ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun y => y - ((l ⋆₃ y) / (l ⋆₃ l)) • l
    map_add' := by
      intro a b
      simp only [dot_add,add_div,add_smul]
      abel
    map_smul' := by
      intro r a
      simp only [dot_mul,mul_div_assoc, RingHom.id_apply,smul_sub,smul_smul]
  } : V ℝ →ₗ[ℝ] V ℝ)

theorem normal (a : l ≠ 0) (u : V ℝ) : l ⋆₃ onto l u = 0 := by
  change l ⋆₃ (u - ((l ⋆₃ u) / (l ⋆₃ l)) • l) = _
  rw [dot_sub,dot_mul,div_mul_cancel₀ _ (sq_positive a).ne',sub_self]

theorem onto_eq (b : l ⋆₃ x = 0) : onto l x = x := by
  change x - ((l ⋆₃ x) / (l ⋆₃ l)) • l = _
  rw [b,zero_div,zero_smul,sub_zero]

def shift (l : V ℝ) : State →L[ℝ] State :=
  (onto l).prodMap ((onto l).prodMap (ContinuousLinearMap.id ℝ _))

def Plane (l : V ℝ) (z : State) : Prop :=
  l ⋆₃ z.1 = 0 ∧ l ⋆₃ z.2.1 = 0

theorem image (a : l ≠ 0) (z : State) : Plane l (shift l z) :=
  ⟨normal a z.1,normal a z.2.1⟩

theorem fixed (b : Plane l z) : shift l z = z := by
  change (onto l z.1,onto l z.2.1,z.2.2) = _
  rw [onto_eq b.1,onto_eq b.2]

theorem image_iff (a : l ≠ 0) : shift l z = z ↔ Plane l z :=
  ⟨fun r => r ▸ image a z, fixed⟩

theorem Plane.parallel (q : Plane l z) : l ×₃ biv z = 0 := by
  rw [biv,double_cross,q.1,q.2,zero_smul,zero_smul,sub_zero]

theorem Plane.outer (q : Plane l z) (j : l ×₃ p.L = 0) : l ×₃ p.C z = 0 := by
  rw [Site.C,cross_diff,j,cross_scaled,q.parallel,smul_zero,sub_zero]

theorem Plane.ray (q : Plane l z) (j : l ×₃ p.L = 0) : l ⋆₃ p.n z = 0 := by
  rw [Site.n,dot_cycle,q.outer j,dot_comm,dot_zero]

end
end Three.PoleFlat
