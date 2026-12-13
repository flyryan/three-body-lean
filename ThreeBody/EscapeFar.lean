module

public import ThreeBody.EscapeInitial

/-! # The same body escapes from both members of a bounded pair in both time directions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

lemma distant {l : Filter ℝ} {X Y : ℝ → ℂ} {L : ℝ}
    (hp : ∀ t, ‖X t‖ ≤ L) (hy : Tendsto (fun t => ‖Y t‖) l atTop) :
    Tendsto (fun t => ‖Y t - X t‖) l atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [tendsto_atTop.1 hy (R+L)] with t ht
  exact le_trans (by linarith only [ht,hp t]) (norm_sub_norm_le (Y t) (X t))

namespace Jacobi
variable (J : Jacobi δ e x u y v)
include J

lemma fixed_pair (ha : 0 < a) (k : ℝ) :
    ∃ L, ∀ t, ‖(recover a k x y t).2.1 - (recover a k x y t).1‖ ≤ L := by
  obtain ⟨L,hL⟩ := J.bounded
  refine ⟨a * L,fun t => ?_⟩
  rw [recover,base_eq,norm_smul_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left (hL _) ha.le

lemma recedes {l : Filter ℝ} (ha : 0 < a)
    (hy : Tendsto (fun t => ‖y (k*t)‖) l atTop) :
    Tendsto (fun t => ‖(recover a k x y t).2.2 - (recover a k x y t).1‖) l atTop ∧
    Tendsto (fun t => ‖(recover a k x y t).2.2 - (recover a k x y t).2.1‖) l atTop := by
  obtain ⟨L,hL⟩ := J.bounded
  have hp (t : ℝ) : ‖(1/2:ℝ) • x (k*t)‖ ≤ (1/2)*L := by
    rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left (hL _) (by norm_num)
  have hn (t : ℝ) : ‖-((1/2:ℝ) • x (k*t))‖ ≤ (1/2)*L := by
    rw [norm_neg]
    exact hp _
  simp only [recover,minus_eq,plus_eq,norm_smul_of_nonneg ha.le]
  constructor
  · simpa only [sub_neg_eq_add] using (distant hn hy).const_mul_atTop ha
  · exact (distant hp hy).const_mul_atTop ha

end Jacobi

end ThreeBody.Release.Escape
