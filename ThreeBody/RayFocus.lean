module

public import ThreeBody.RayTrack

/-! # A bounded pair of coordinates through a transverse focus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P : Track}

lemma restoring_pos (M : Masses) (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < restoring M x p := by
  have hc : 0 < C M := mul_pos M.h₂ (add_pos M.h₁ M.h₃)
  have := J_pos M x
  exact add_pos_of_pos_of_nonneg (B_pos M hx) (by positivity)

namespace Regular
variable (H : Regular M h T P)
include H

lemma Jc : ContinuousOn (fun t => J M (P.x t)) (Icc 0 T) := by
  have := H.xc
  unfold J
  fun_prop

lemma Ac : ContinuousOn (fun t => A M (P.x t)) (Icc 0 T) := by
  have := H.xc
  unfold A
  fun_prop

lemma drift_cont : ContinuousOn (fun t => drift M (P.x t) (P.p t) (P.v t)) (Icc 0 T) :=
  (H.radial.div_const _).add
    (((H.Ac.const_mul _).mul H.pc).div H.Jc (fun _ _ => (J_pos _ _).ne'))

lemma restoring_cont : ContinuousOn (fun t => restoring M (P.x t) (P.p t)) (Icc 0 T) :=
  H.Bc.add (((H.pc.pow 2).const_mul _).div H.Jc (fun _ _ => (J_pos _ _).ne'))

end Regular

/-- Dividing both transverse components by their sum keeps the terminal
values finite. The quotient vanishes exactly at the end. -/
def Y (P : Track) (T t : ℝ) := if t < T then (1+P.k t)⁻¹ else 0
def eta (P : Track) (T t : ℝ) := 1-Y P T t

def correction (M : Masses) (P : Track) (T t : ℝ) :=
  (1-drift M (P.x t) (P.p t) (P.v t)) * eta P T t -
    restoring M (P.x t) (P.p t) * Y P T t

namespace Focus
variable (H : Focus M h T P)
include H

lemma k_nonneg (ht : t ∈ Ico 0 T) : 0 ≤ P.k t := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,H.zero]
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hj := hi.trans Ico_subset_Icc_self
  have hk : ContinuousOn P.k (Icc 0 t) :=
    fun u hu => (H.dk _ (hi hu)).continuousAt.continuousWithinAt
  apply factor_nonneg hp ((H.clock.mono hj).mul (hk.add (H.drift_cont.mono hj))) hk H.zero.ge
  intro u hu
  have hw := Ioo_subset_Icc_self hu
  refine ⟨_,H.dk _ (hi hw),?_⟩
  simp only [rhs,Pi.mul_apply,Pi.add_apply]
  linarith only [mul_pos (H.tick _ (hj hw)) (restoring_pos M (P.p u) (H.inside _ (hj hw)))]

lemma Y_pos (ht : t ∈ Ico 0 T) : 0 < Y P T t := by
  rw [Y,ite_eq_left ht.2]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (H.k_nonneg ht))

lemma Y_start : Y P T 0 = 1 := by rw [Y,ite_eq_left H.time,H.zero,add_zero,inv_one]

lemma eta_start : eta P T 0 = 0 := by rw [eta,H.Y_start,sub_self]

lemma Y_cont : ContinuousOn (Y P T) (Icc 0 T) := by
  intro t ht
  rcases ht.2.eq_or_lt with h|h
  · subst t
    have ha : Tendsto (fun t => 1+P.k t) (𝓝[<] T) atTop := by
      apply tendsto_atTop_mono _ H.stop
      exact fun t => le_add_of_nonneg_left zero_le_one
    have he : ContinuousWithinAt (Y P T) (Iio T) T := by
      rw [ContinuousWithinAt,Y,ite_eq_right (lt_irrefl _)]
      apply ha.inv_tendsto_atTop.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Y,Pi.inv_apply,ite_eq_left (show u < T from hu)]
    exact he.insert.mono fun u hu => hu.2.eq_or_lt
  have hw : t ∈ Ico 0 T := ⟨ht.1,h⟩
  apply ContinuousAt.continuousWithinAt
  apply (((H.dk _ hw).continuousAt.const_add 1).inv₀
    (add_pos_of_pos_of_nonneg one_pos (H.k_nonneg hw)).ne').congr
  filter_upwards [gt_mem_nhds h] with u hu
  simp only [Y,Pi.inv_apply,ite_eq_left (show u < T from hu)]

lemma eta_cont : ContinuousOn (eta P T) (Icc 0 T) := continuousOn_const.sub H.Y_cont

lemma correction_cont : ContinuousOn (correction M P T) (Icc 0 T) :=
  ((continuousOn_const.sub H.drift_cont).mul H.eta_cont).sub (H.restoring_cont.mul H.Y_cont)

end Focus

end ThreeBody.Release.Cut
