module

public import ThreeBody.RayResponse
public import ThreeBody.RayOrder

/-! # A strict sign for each rightward transverse response up to its last instant -/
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

def lead (M : Masses) (P : Track) (T t : ℝ) :=
  W M (P.x t)*eta P T t - B M (P.x t)*P.p t*Y P T t

def multiplier (M : Masses) (P : Track) (T t : ℝ) :=
  P.rate t*(drift M (P.x t) (P.p t) (P.v t)+correction M P T t+
    P.p t*(dW M (P.x t)+B M (P.x t))/W M (P.x t))

lemma lead_cont : ContinuousOn (lead M P T) (Icc 0 T) :=
  (H.Wc.mul H.eta_cont).sub ((H.Bc.mul H.pc).mul H.Y_cont)

lemma mult_cont (ha : 0 < W M (P.x 0)) :
    ContinuousOn (multiplier M P T) (Icc 0 T) :=
  H.clock.mul ((H.drift_cont.add H.correction_cont).add
    ((H.pc.mul (H.dWc.add H.Bc)).div H.Wc (fun _ ht => (H.W_positive ha ht).ne')))

omit H in
lemma lead_formula (M : Masses) (p v y b c r : ℝ) (hw : 0 < W M x) :
    dW M x*(r*p)*b +
      W M x*(r*(drift M x p v*b+restoring M x p*y+c*b)) -
      ((dB M x*(r*p)*p + B M x*(r*(W M x + v*p/2)))*y +
        B M x*p*(r*(-b+c*y))) =
    r*(drift M x p v+c+p*(dW M x+B M x)/W M x)*(W M x*b-B M x*p*y) +
      r*(p^2*y*numerator M x/(J M x*W M x)) := by
  have hj := J_pos M x
  unfold drift restoring numerator
  field_simp
  ring

lemma lead_deriv (ha : 0 < W M (P.x 0)) (ht : t ∈ Ico 0 T) :
    HasDerivAt (lead M P T)
      (multiplier M P T t * lead M P T t +
        P.rate t * (P.p t^2 * Y P T t * numerator M (P.x t) /
          (J M (P.x t)*W M (P.x t)))) t := by
  have hu := Ico_subset_Icc_self ht
  have hb := (B_deriv M (H.inside _ hu)).comp t (H.dx _ hu)
  have hd := ((H.dw hu).mul (H.dEta ht)).sub ((hb.mul (H.dp _ hu)).mul (H.dY ht))
  convert! hd using 1
  exact (lead_formula M (P.p t) (P.v t) (Y P T t) (eta P T t) (correction M P T t)
    (P.rate t) (H.W_positive ha hu)).symm

theorem lead_positive (ha : 0 < W M (P.x 0)) (ht : t ∈ Ioc 0 T) :
    0 < lead M P T t := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  apply factor_positive ht.1 ((H.mult_cont ha).mono hi) (H.lead_cont.mono hi)
    (by simp [lead,H.eta_start,H.rest])
  intro u hu
  have hv : u ∈ Ico 0 T := ⟨hu.1.le,hu.2.trans_le ht.2⟩
  have hw := Ico_subset_Icc_self hv
  refine ⟨_,H.lead_deriv ha hv,lt_add_of_pos_right _ ?_⟩
  exact mul_pos (H.tick _ hw) (div_pos (mul_pos (mul_pos
    (sq_pos_of_pos (H.p_positive ha ⟨hu.1,hv.2.le⟩)) (H.Y_pos hv))
      (numerator_pos M (H.inside _ hw))) (mul_pos (J_pos M _) (H.W_positive ha hw)))

end Focus

end ThreeBody.Release.Cut
