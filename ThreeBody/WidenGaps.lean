module

public import ThreeBody.Widen

/-! # The three simultaneous gap inequalities for the trial displacement -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Spread
open Sundman

lemma ray_neg (x : E) : ray (-x) = - ray x := by
  rw [ray,norm_neg,smul_neg,ray]

theorem wide_gaps (ho : ordinary Q) (ht : 0 ≤ t) :
    ‖leftGap Q‖+t ≤ ‖leftGap (Q+t • wide Q)‖ ∧
    ‖rightGap Q‖+t ≤ ‖rightGap (Q+t • wide Q)‖ ∧
    ‖Q.2.2-Q.1‖+t ≤ ‖(Q+t • wide Q).2.2-(Q+t • wide Q).1‖ := by
  obtain ⟨hx,hy,hz⟩ := lengths ho
  change 0 < ‖leftGap Q‖ at hx
  change 0 < ‖rightGap Q‖ at hy
  have h₁ := ray_mono hz hy
  have h₂ := ray_mono hz hx
  have h₃ := ray_mono hx (show 0 < ‖-rightGap Q‖ by rw [norm_neg];exact hy)
  rw [show Q.2.2-Q.1-rightGap Q = leftGap Q by unfold leftGap rightGap;abel,
    inner_sub_left] at h₁
  rw [show Q.2.2-Q.1-leftGap Q = rightGap Q by unfold leftGap rightGap;abel,
    inner_sub_left] at h₂
  rw [sub_neg_eq_add,gap_sum,ray_neg,sub_neg_eq_add,inner_add_left] at h₃
  have eq₁ : leftGap (Q+t • wide Q) = leftGap Q+t • leftGap (wide Q) := by
    simp only [leftGap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    module
  have eq₂ : rightGap (Q+t • wide Q) = rightGap Q+t • rightGap (wide Q) := by
    simp only [rightGap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    module
  have eq₃ : (Q+t • wide Q).2.2-(Q+t • wide Q).1 =
      (Q.2.2-Q.1)+t • ((wide Q).2.2-(wide Q).1) := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    module
  rw [eq₁,eq₂,eq₃]
  refine ⟨ray_away hx ?_ ht,ray_away hy ?_ ht,ray_away hz ?_ ht⟩
  · change ‖leftGap Q‖ ≤ ⟪(wide Q).2.1 - (wide Q).1,leftGap Q⟫
    simp only [wide,inner_sub_left,real_inner_smul_left,inner_neg_left,ray_pair hx]
    linarith only [h₁]
  · change ‖rightGap Q‖ ≤ ⟪(wide Q).2.2 - (wide Q).2.1,rightGap Q⟫
    simp only [wide,inner_sub_left,real_inner_smul_left,inner_add_left,ray_pair hy]
    linarith only [h₂]
  simp only [wide,inner_sub_left,real_inner_smul_left,inner_add_left,inner_neg_left,ray_pair hz]
  linarith only [h₃]

end Spread

end ThreeBody.Release
