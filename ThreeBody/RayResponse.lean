module

public import ThreeBody.RayFocus

/-! # The transverse equations in bounded coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Focus
variable (H : Focus M h T P)
include H

omit H in
lemma height_rate {k a c r : ℝ} (hk : 0 < 1+k) :
    -(r*(k^2+a*k+c))/(1+k)^2 =
      r * (-(1-(1+k)⁻¹)+((1-a)*(1-(1+k)⁻¹)-c*(1+k)⁻¹)*(1+k)⁻¹) := by
  field_simp
  ring

lemma dY (ht : t ∈ Ico 0 T) : HasDerivAt (Y P T)
    (P.rate t * (-eta P T t + correction M P T t * Y P T t)) t := by
  have hp := add_pos_of_pos_of_nonneg one_pos (H.k_nonneg ht)
  have hd := ((H.dk t ht).const_add 1).inv hp.ne'
  have he : HasDerivAt (Y P T) (-(P.rate t * rhs M (P.x t) (P.p t) (P.v t) (P.k t))
      / (1+P.k t)^2) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht.2] with u hu
    simp only [Pi.inv_apply,Y,ite_eq_left (show u < T from hu)]
  simp only [correction,eta,Y,ite_eq_left ht.2,rhs] at he ⊢
  rwa [height_rate hp] at he

lemma dEta (ht : t ∈ Ico 0 T) : HasDerivAt (eta P T)
    (P.rate t * (drift M (P.x t) (P.p t) (P.v t)*eta P T t +
      restoring M (P.x t) (P.p t)*Y P T t + correction M P T t * eta P T t)) t := by
  convert! (H.dY ht).const_sub 1 using 1
  unfold correction eta
  ring

theorem Y_nonneg (ht : t ∈ Icc 0 T) : 0 ≤ Y P T t := by
  rcases ht.2.eq_or_lt with he|he
  · simp [Y,he]
  exact (H.Y_pos ⟨ht.1,he⟩).le

end Focus

end ThreeBody.Release.Cut
