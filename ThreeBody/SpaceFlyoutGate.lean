module

public import ThreeBody.SpaceFlyoutCoordinates

/-! # Checking the four scale and direction conditions at time 67 -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open ThreeBody.Space.Burrau Flyout
open Enclosures

variable {x y u w : E}

lemma Position.pair_size (h : Position x y) : 0 < ‖x‖ ∧ ‖x‖ < 14 := by
  have ha := PiLp.norm_apply_le x 1
  constructor
  · linarith only [h.x1.1,le_abs_self (x 1), show |x 1| ≤ ‖x‖ from ha]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm3]
  have h₀ : |x 0| ≤ 3 := abs_le.mpr ⟨by linarith [h.x0.1], by linarith [h.x0.2]⟩
  have h₁ : |x 1| ≤ 13 := abs_le.mpr ⟨by linarith [h.x1.1], by linarith [h.x1.2]⟩
  have a := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h₀
  have b := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h₁
  have c := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h.x2
  rw [sq_abs] at a b c
  linarith only [a,b,c]

lemma Position.outer_size (h : Position x y) : 57 ≤ ‖y‖ ∧ ‖y‖ ≤ 58 := by
  have e : 0 ≤ y 0 := by linarith [h.y0.1]
  have f : 0 ≤ y 1 := by linarith [h.y1.1]
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [norm3]
    linarith only [(sq_le_sq₀ (by norm_num) e).mpr h.y0.1,
      (sq_le_sq₀ (by norm_num) f).mpr h.y1.1,sq_nonneg (y 2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm3]
  have g := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h.y2
  rw [sq_abs] at g
  linarith only [(sq_le_sq₀ e (by norm_num)).mpr h.y0.2,
    (sq_le_sq₀ f (by norm_num)).mpr h.y1.2,g]

lemma dot_bound (h : Position x y) (k : Velocity u w) : 284 ≤ ⟪y,w⟫ := by
  have a := mul_le_mul h.y0.1 k.w0 (by norm_num) (by linarith [h.y0.1])
  have b := mul_le_mul h.y1.1 k.w1 (by norm_num) (by linarith [h.y1.1])
  have c := mul_le_mul h.y2 k.w2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at c
  rw [dot3]
  linarith only [a,b,(abs_le.mp c).1]

lemma spin_bound (h : Position x y) (k : Velocity u w) : 7/4 ≤ |det x u| := by
  have a := mul_le_mul (neg_le_neg h.x0.1) (neg_le_neg k.u1.1)
    (by linarith [k.u1.2]) (by norm_num)
  have b := mul_le_mul h.x1.1 k.u0 (by norm_num) (by linarith [h.x1.1])
  unfold det
  exact le_trans (by linarith only [a,b]) (neg_le_abs _)

lemma escape_values (hp : ‖Q-realize finalBox.q‖ ≤ (1/10000:ℚ))
    (hv : ‖V-realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    Flyout.Ready system 14 4 1 (-250) Q V ∧ 57 ≤ ‖Flyout.offset system Q‖ := by
  have h := q_bounds hp
  have k := v_bounds hv
  obtain ⟨a,b⟩ := h.outer_size
  have r : 0 < ‖Flyout.offset system Q‖ := by linarith
  have hs : 284/58 ≤ Flyout.speed system Q V := by
    rw [Flyout.speed, ThreeBody.Space.Burrau.Early.outward, le_div_iff₀ r]
    linarith only [b,dot_bound h k]
  have hc : 2*factor system / ‖Flyout.offset system Q‖ ≤ 429/57 := by
    rw [div_le_iff₀ r]
    rw [show 2*factor system = 429 by norm_num [factor,system,Masses.total]]
    linarith only [a]
  refine ⟨⟨⟨by norm_num,by norm_num,by norm_num,?_⟩,h.pair_size.2,
    by linarith only [a],by linarith only [hs],?_,?_⟩,a⟩
  · norm_num [system,budget,outerMass,Masses.total]
  · rw [credit]
    linarith only [hc,pow_le_pow_left₀ (by norm_num) hs 2]
  · rw [show 1+system.G*system.m₁/(12*4) = 7/4 by norm_num [system]]
    exact spin_bound h k

end Newton.Pythagoras

end ThreeBody.Space
