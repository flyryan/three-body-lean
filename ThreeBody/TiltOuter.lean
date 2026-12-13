module

public import ThreeBody.TiltExample
public import ThreeBody.ObliqueSeparation

/-! # Cancellation of the inner force in the outer acceleration -/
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

def outerCap (M : Masses) := M.G * M.total * (4 * combined M)
lemma outerCap_pos (M : Masses) : 0 < outerCap M :=
  mul_pos (mul_pos M.grav M.total_pos) (mul_pos (by norm_num) (combined_pos M))

lemma acceleration (M : Masses) (Q : Bodies E) :
    y M (M.accel Q) =
      (M.G*M.total) • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)) := by
  simp only [y,x,rightGap,Masses.accel,Masses.total]
  module

lemma pull_bound (u : E) (he : 0 < e) (hu : 1/2 < e*‖u‖) :
    ‖pull u‖ ≤ 4*e^2 := by
  have hh := (show (0:ℝ) < 1/2 by norm_num).trans hu
  have hp := pos_of_mul_pos_right hh he.le
  rw [pull,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos hp 3)).le]
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) hu.le 2
  rw [mul_pow] at h
  field_simp
  nlinarith only [h]

lemma accel_bound (M : Masses) (he : 0 < e) (ha : 1/2 < e*left Q)
    (hb : 1/2 < e*right Q) : ‖y M (M.accel Q)‖ ≤ outerCap M * e^2 := by
  have hp := mul_pos M.grav M.total_pos
  rw [acceleration,norm_smul,Real.norm_of_nonneg hp.le,outerCap,mul_assoc (M.G*M.total)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg M.h₂.le,Real.norm_of_nonneg M.h₃.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pull_bound _ he ha) M.h₂.le)
    (mul_le_mul_of_nonneg_left (pull_bound _ he hb) M.h₃.le)).trans (by unfold combined; linarith)

lemma rest_distance {f g h : ℝ → E} (hT : 0 < T) (hk : 0 ≤ k) (ht : t ∈ Icc 0 T)
    (hf : ContinuousOn f (Icc 0 T)) (hr : g 0 = 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt f (g t) t)
    (hv : ∀ t ∈ Ico 0 T, HasDerivAt g (h t) t)
    (hb : ∀ t ∈ Ico 0 T, ‖h t‖ ≤ k) :
    ‖f t - f 0‖ ≤ k * T^2 := by
  have hs (s) (hh : s ∈ Ico 0 T) : ‖g s‖ ≤ k*T := by
    have hi : Icc 0 s ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hh.2⟩
    have hw := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := g) (a := 0) (b := s) (C := k)
      (fun x u => (hv _ (hi u)).continuousAt.continuousWithinAt)
      (fun x u => (hv x (hi (Ico_subset_Icc_self u))).hasDerivWithinAt)
      (fun x u => hb x (hi (Ico_subset_Icc_self u))) s (right_mem_Icc.mpr hh.1)
    rw [hr,sub_zero,sub_zero] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left hh.2.le hk)
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment hf
    (fun x u => (hd _ u).hasDerivWithinAt) hs t ht
  rw [sub_zero] at hm
  rw [sq,← mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hk hT.le))

end Far

end ThreeBody.Release
