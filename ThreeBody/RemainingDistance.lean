module

public import ThreeBody.RemainingGap

/-! # Uniform endpoint estimates in the three labeled distances -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h a b : ℝ}

lemma distance_bounds {s z : Triple} (hd : dist s z ≤ r) :
    |s.1-z.1| ≤ r ∧ |s.2.1-z.2.1| ≤ r ∧ |s.2.2-z.2.2| ≤ r := by
  simpa only [Prod.dist_eq,max_le_iff,Real.dist_eq] using hd

omit [InnerProductSpace ℝ E] in
lemma lengths_lipschitz (Q V : Bodies E) :
    dist (distances Q) (distances V) ≤ 2 * dist Q V := by
  have hb : dist Q.1 V.1 ≤ dist Q V ∧ dist Q.2.1 V.2.1 ≤ dist Q V ∧
      dist Q.2.2 V.2.2 ≤ dist Q V := by
    simp [Prod.dist_eq,le_max_iff]
  have hh {x y u w : E} (hx : dist x u ≤ dist Q V) (hy : dist y w ≤ dist Q V) :
      dist ‖x-y‖ ‖u-w‖ ≤ 2 * dist Q V := by
    rw [Real.dist_eq]
    have hw := abs_norm_sub_norm_le (x-y) (u-w)
    rw [show x-y-(u-w) = x-u-(y-w) by abel] at hw
    rw [dist_eq_norm] at hx hy
    exact hw.trans ((norm_sub_le _ _).trans (by linarith only [hx,hy]))
  rw [distances,distances,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  exact ⟨hh hb.2.1 hb.1,hh hb.2.2 hb.2.1,hh hb.2.2 hb.1⟩

def lengthCost (M : Masses) (h : ℝ) := 8*h*timeBound M h / leastMass M

theorem lengthCost_pos (M : Masses) (hh : 0 < h) : 0 < lengthCost M h :=
  div_pos (mul_pos (mul_pos (by norm_num) hh) (timeBound_pos M hh)) (least_pos M)

theorem Contact.final_lengths (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (ht : t ∈ Icc 0 T) :
    dist (distances (q t)) (distances (q T)) ^ 2 ≤ (T-t)*lengthCost M h := by
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h',dist_self,sub_self,zero_mul];norm_num
  have hp := H.to_end ⟨ht.1,h'⟩
  have hl := H.time_lt
  rw [he] at hp hl
  rw [dist_comm]
  apply (pow_le_pow_left₀ dist_nonneg (lengths_lipschitz _ _) 2).trans
  rw [lengthCost,← mul_div_assoc,le_div_iff₀ (least_pos M)]
  linarith only [hp,mul_le_mul_of_nonneg_left hl.le (mul_pos (sub_pos.mpr h') hh).le]

def diameterCap (M : Masses) (h b : ℝ) := b + √(timeBound M h * lengthCost M h)

theorem diameterCap_pos (M : Masses) (h : ℝ) (hb : 0 < b) :
    0 < diameterCap M h b := add_pos_of_pos_of_nonneg hb (sqrt_nonneg _)

theorem Contact.all_lengths (H : Contact M T q v) (hh : 0 < h)
    (he : M.binding (q 0) = h) (hb : ‖distances (q T)‖ ≤ b) (ht : t ∈ Icc 0 T) :
    ‖distances (q t)‖ ≤ diameterCap M h b := by
  have hl := H.time_lt
  rw [he] at hl
  have h₁ := (H.final_lengths hh he ht).trans (mul_le_mul_of_nonneg_right
    ((sub_le_self T ht.1).trans hl.le) (lengthCost_pos M hh).le)
  have h₂ := le_sqrt_of_sq_le h₁
  rw [dist_eq_norm] at h₂
  have hu := (abs_le.mp ((abs_norm_sub_norm_le (distances (q t)) (distances (q T))).trans
    h₂)).2
  unfold diameterCap
  linarith only [hb,hu]

end ThreeBody.Release
