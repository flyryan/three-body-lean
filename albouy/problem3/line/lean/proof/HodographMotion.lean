import LineAllFinal

/-! The Kepler equation on one directed edge, without discarding radial motions. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


def energy (k R : E) (U : V E) := U ⋆₃ U-2*k/R
def eccentric (k : E) (N U H : V E) := U ×₃ H - k • N

structure Motion (D : E → E) (k R : E) (N U H : V E) : Prop where
  law : Law D
  parameter : D k=0
  mass : k≠0
  size : R≠0
  unit : N ⋆₃ N=1
  spin : H=(R • N) ×₃ U
  speed : D ∘ (R • N)=U
  force : D ∘ U=(-k/R^2) • N

namespace Motion
variable (a : Motion D k R N U H)
include a

lemma normal_ne : N≠0 := by
  intro e
  have v := a.unit
  rw [e,zero_dot] at v
  exact zero_ne_one v

lemma normal : H ⋆₃ N=0 := by
  rw [a.spin,scaled_cross,mul_dot,cross_dot_l,mul_zero]

lemma plane : H ⋆₃ U=0 := by rw [a.spin,cross_dot_r]

lemma divided : D R • N+R • (D ∘ N)=U := by
  rw [←dif_smul a.law,a.speed]

lemma constant : D ∘ H=0 := by
  rw [a.spin,dif_cross a.law,a.speed,a.force,cross_self,scaled_cross,
    cross_scaled,cross_self,smul_zero,smul_zero,add_zero]

lemma tangent [CharZero E] : N ⋆₃ (D ∘ N)=0 := by
  have h := dif_dot a.law N N
  rw [a.unit,a.law.one,dot_comm (D ∘ N)] at h
  exact (mul_eq_zero.mp ((two_mul _).trans h.symm)).resolve_left two_ne_zero

lemma radial [CharZero E] : D R=N ⋆₃ U := by
  have e := congrArg (fun z => N ⋆₃ z) a.divided
  change N ⋆₃ (D R • N + R • (D ∘ N)) = N ⋆₃ U at e
  rw [dot_add,dot_mul,dot_mul,a.unit,a.tangent,mul_one,mul_zero,add_zero] at e
  exact e

end Motion

end
end Three.Hodograph
