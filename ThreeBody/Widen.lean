module

public import ThreeBody.HillRay

/-! # Moving three points so that every pair separates at unit speed or faster -/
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

def ray (x : E) := ‖x‖⁻¹ • x

lemma ray_norm {x : E} (hx : 0 < ‖x‖) : ‖ray x‖ = 1 := by
  rw [ray,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']

lemma ray_pair {x : E} (hx : 0 < ‖x‖) : ⟪ray x,x⟫ = ‖x‖ := by
  rw [ray,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

lemma ray_mono {x y : E} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    0 ≤ ⟪ray x - ray y,x-y⟫ := by
  have hp := real_inner_le_norm (ray x) y
  have hq := real_inner_le_norm (ray y) x
  rw [ray_norm hx,one_mul] at hp
  rw [ray_norm hy,one_mul] at hq
  rw [inner_sub_left,inner_sub_right,inner_sub_right,ray_pair hx,ray_pair hy]
  linarith only [hp,hq]

lemma ray_away {x y : E} (hx : 0 < ‖x‖) (hy : ‖x‖ ≤ ⟪y,x⟫) (hu : 0 ≤ t) :
    ‖x‖+t ≤ ‖x+t • y‖ := by
  apply le_of_mul_le_mul_right _ hx
  have h := real_inner_le_norm (x+t • y) x
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  linarith only [h,mul_le_mul_of_nonneg_left hy hu]

def wide (Q : Bodies E) : Bodies E :=
  let x := ray (leftGap Q)
  let y := ray (rightGap Q)
  let z := ray (Q.2.2-Q.1)
  ((2:ℝ)⁻¹ • (-x-z),(2:ℝ)⁻¹ • (x-y),(2:ℝ)⁻¹ • (z+y))

lemma wide_le (ho : ordinary Q) :
    ‖distances (wide Q)‖ ≤ 2 := by
  obtain ⟨hx,hy,hz⟩ := lengths ho
  have h₁ : ‖ray (leftGap Q)‖ = 1 := ray_norm hx
  have h₂ : ‖ray (rightGap Q)‖ = 1 := ray_norm hy
  have h₃ := ray_norm hz
  have ha : ‖(wide Q).1‖ ≤ 1 := by
    simp only [wide,norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2⁻¹ by norm_num)]
    have hw := norm_sub_le (-ray (leftGap Q)) (ray (Q.2.2-Q.1))
    rw [norm_neg,h₁,h₃] at hw
    linarith only [hw]
  have hb : ‖(wide Q).2.1‖ ≤ 1 := by
    simp only [wide,norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2⁻¹ by norm_num)]
    linarith only [norm_sub_le (ray (leftGap Q)) (ray (rightGap Q)),h₁,h₂]
  have hc : ‖(wide Q).2.2‖ ≤ 1 := by
    simp only [wide,norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2⁻¹ by norm_num)]
    linarith only [norm_add_le (ray (Q.2.2-Q.1)) (ray (rightGap Q)),h₃,h₂]
  have aux {x y : E} (h : ‖x‖ ≤ 1) (g : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [h,g])
  simp only [distances,Prod.norm_def,max_le_iff,norm_norm]
  exact ⟨aux hb ha,aux hc hb,aux hc ha⟩

end Spread

end ThreeBody.Release
