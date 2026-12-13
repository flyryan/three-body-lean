module

public import ThreeBody.OrbitMomentum

/-! # An exact equation for the scaled distance from the third body to the close pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma outer_norm_deriv (H : FirstContact M T q v) (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun u => ‖y M (q u)‖)
      (⟪y M (v t),y M (q t)⟫ / ‖y M (q t)‖) t := by
  have hy := outer_pos M (H.rank _ ht)
  have hd := ((axes_deriv M (H.speed _ ht)).2.norm_sq).sqrt (sq_pos_of_pos hy).ne'
  simp only [Real.sqrt_sq (norm_nonneg _),real_inner_comm (y M (v t)) (y M (q t))] at hd
  convert! hd using 1
  field_simp

lemma orbit_deriv (H : FirstContact M T q v) (e : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun u => e * radius M (q u)) (outward M e (q t) (v t)) t := by
  convert! ((outer_norm_deriv H ht).div_const (combined M)).const_mul e using 1
  unfold outward
  ring

lemma outer_speed_deriv (H : FirstContact M T q v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => ⟪y M (v u),y M (q u)⟫ / ‖y M (q u)‖)
    (⟪y M (M.accel (q t)),y M (q t)⟫ / ‖y M (q t)‖ +
      mass M ^ 2 * impulse M (q t) (v t) ^ 2 / ‖y M (q t)‖ ^ 3) t := by
  have hi := Ioo_subset_Ico_self ht
  have hy := outer_pos M (H.rank _ hi)
  have hd := (axes_deriv M (H.speed _ hi)).2
  have hv := (axes_deriv M (H.newton _ hi)).2
  have hs := outer_spin (H.rank _ hi) (H.toContact.segment.spin _ ht)
  convert! ((hv.inner ℝ hd).div (outer_norm_deriv H hi) hy.ne') using 1
  rw [real_inner_self_eq_norm_sq,← hs]
  field_simp
  ring

lemma outer_scaled_deriv (H : FirstContact M T q v) (he : 0 < e) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => outward M e (q u) (v u))
    (e^3 * (outerField M (e*left (q t)) (e*right (q t)) (e*radius M (q t))
      (e*‖x (q t)‖) (cosine M (q t)) +
      centrifugal M e (e*radius M (q t)) (impulse M (q t) (v t)))) t := by
  have hq := H.rank _ (Ioo_subset_Ico_self ht)
  have hr := radius_pos M hq
  have hm := combined_pos M
  convert! (outer_speed_deriv H ht).const_mul (e/combined M) using 1
  rw [mul_add,mul_add,outer_field M hq he,← mu_radius,centrifugal,scaleSpin]
  congr 1
  field_simp

end Far

end ThreeBody.Release
