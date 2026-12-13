module

public import ThreeBody.RemainingDistance

/-! # Projecting a fall perpendicular to the final line -/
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

lemma perpendicular (u : E) :
    ∃ L : E →L[ℝ] E, L u = 0 ∧ ∀ x : E, L x = 0 → ∃ a : ℝ, x = a • u := by
  by_cases hu : u = 0
  · exact ⟨ContinuousLinearMap.id ℝ E,hu,fun x hx => ⟨0,by rw [zero_smul];exact hx⟩⟩
  let L : E →L[ℝ] E :=
    (‖u‖^2 : ℝ) • ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u
  refine ⟨L,?_,?_⟩
  · change (‖u‖^2 : ℝ) • u - ⟪u,u⟫ • u = 0
    rw [real_inner_self_eq_norm_sq,sub_self]
  intro x hx
  change (‖u‖^2 : ℝ) • x - ⟪u,x⟫ • u = 0 at hx
  refine ⟨(‖u‖^2)⁻¹ * ⟪u,x⟫,?_⟩
  rw [mul_smul,← sub_eq_zero.mp hx,inv_smul_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]

def projectAll (L : E →L[ℝ] E) : Bodies E →L[ℝ] Bodies E := L.prodMap (L.prodMap L)

lemma project_in_triangle (hq : triangle Q) (hl : lineup V) :
    ∃ L : E →L[ℝ] E, L (leftGap V) = 0 ∧ L (rightGap V) = 0 ∧
      0 < ‖projectAll L Q - projectAll L V‖ := by
  obtain ⟨u,a,b,ha,hb⟩ := hl
  obtain ⟨L,hu,hL⟩ := perpendicular u
  have hx : L (leftGap V) = 0 := by rw [ha,map_smul,hu,smul_zero]
  have hy : L (rightGap V) = 0 := by rw [hb,map_smul,hu,smul_zero]
  refine ⟨L,hx,hy,norm_pos_iff.mpr (sub_ne_zero.mpr ?_)⟩
  intro eq
  change (L Q.1,L Q.2.1,L Q.2.2) = (L V.1,L V.2.1,L V.2.2) at eq
  simp only [Prod.mk.injEq] at eq
  have h₁ : L (leftGap Q) = 0 := by
    unfold leftGap at *
    rw [map_sub,eq.1,eq.2.1,← map_sub,hx]
  have h₂ : L (rightGap Q) = 0 := by
    unfold rightGap at *
    rw [map_sub,eq.2.1,eq.2.2,← map_sub,hy]
  obtain ⟨c,hc⟩ := hL _ h₁
  obtain ⟨d,hd⟩ := hL _ h₂
  exact (line_iff Q).mp ⟨u,c,d,hc,hd⟩ hq

lemma gap_projection (L : E →L[ℝ] E) (hx : L (leftGap V) = 0) (hy : L (rightGap V) = 0)
    (hm : ‖projectAll L Q - projectAll L V‖ ≤ b) :
    ‖L (Q.2.1-Q.1)‖ ≤ 2*b ∧ ‖L (Q.2.2-Q.2.1)‖ ≤ 2*b ∧ ‖L (Q.2.2-Q.1)‖ ≤ 2*b := by
  change ‖(L Q.1,L Q.2.1,L Q.2.2) - (L V.1,L V.2.1,L V.2.2)‖ ≤ b at hm
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub] at hm
  have h₁ := sub_eq_zero.mp ((map_sub L V.2.1 V.1).symm.trans hx)
  have h₂ := sub_eq_zero.mp ((map_sub L V.2.2 V.2.1).symm.trans hy)
  rw [h₂,h₁] at hm
  have aux {x y : E} (p : ‖L x - L V.1‖ ≤ b) (w : ‖L y - L V.1‖ ≤ b) :
      ‖L (x-y)‖ ≤ 2*b := by
    rw [map_sub,← sub_sub_sub_cancel_right (L x) (L y) (L V.1),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add p w)
  exact ⟨aux hm.2.1 hm.1,aux hm.2.2 hm.2.1,aux hm.2.2 hm.1⟩

end ThreeBody.Release
