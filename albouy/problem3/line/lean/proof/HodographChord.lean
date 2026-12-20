import HodographConserved

/-! Two velocities on the same Kepler hodograph determine a chord parallel to the sum of the two bearings. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


structure Anchor (D : E → E) (k : E) (N U H n v : V E) : Prop where
  unit : n ⋆₃ n=1
  normal : H ⋆₃ n=0
  plane : H ⋆₃ v=0
  radial : H=0 → n ×₃ v=0
  same : eccentric k N U H=eccentric k n v H
  held : D ∘ n=0
  still : D ∘ v=0

namespace Anchor
variable (a : Motion D k R N U H) (b : Anchor D k N U H n v)
include b

lemma difference : (U-v) ×₃ H=k • (N-n) := by
  rw [cross_flip,cross_diff,cross_flip H U,cross_flip H v,smul_sub]
  have z := b.same
  unfold eccentric at z
  rw [neg_sub,sub_neg_eq_add,add_comm,←sub_eq_add_neg]
  funext i
  have d := congrFun z i
  simp only [Pi.sub_apply] at d ⊢
  linear_combination d

include a
lemma shared (g : H=0) : N=n := by
  have l := b.difference
  rw [g,cross_zero,eq_comm,smul_eq_zero] at l
  exact sub_eq_zero.mp (l.resolve_left a.mass)

lemma chord [LinearOrder E] [IsStrictOrderedRing E] :
    (N+n) ×₃ (U-v)=0 := by
  by_cases h : H=0
  · have f := b.shared a h
    have r := a.spin
    rw [h,f,eq_comm,scaled_cross,smul_eq_zero] at r
    rw [f,sum_cross,cross_diff,r.resolve_left a.size,b.radial h,sub_self,add_zero]
  have c : ((N+n) ×₃ (U-v)) ⋆₃ H=0 := by
    rw [cycle_dot,b.difference,mul_dot,sub_dot,dot_add,dot_add,a.unit,b.unit,dot_comm n,add_comm (N ⋆₃ n),sub_self,mul_zero]
  have o : ((N+n) ×₃ (U-v)) ×₃ H=0 := by
    rw [cross_double,dot_add,dot_sub,a.normal,a.plane,b.normal,b.plane,
      add_zero,sub_self,zero_smul,zero_smul,sub_self]
  have x := double_cross H H ((N+n) ×₃ (U-v))
  rw [cross_flip H ((N+n) ×₃ (U-v)),o,neg_zero,cross_zero,
    dot_comm H ((N+n) ×₃ (U-v)),c,zero_smul,zero_sub,eq_comm,neg_eq_zero,smul_eq_zero] at x
  exact x.resolve_left (Umbilic.pos h).ne'
end Anchor

end
end Three.Hodograph
