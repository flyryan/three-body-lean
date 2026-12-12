module

public import ThreeBody.RadialBound

/-! # The equality case forces all relative velocities to be radial -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Sundman

/-- A common, strictly inward rate for both relative velocities. -/
def contracts (Q V : Bodies E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ leftGap V = (-c) • leftGap Q ∧ rightGap V = (-c) • rightGap Q

theorem residual (M : Masses) (Q V : Bodies E) (c : ℝ) :
    M.spread (c • Q + V) = c^2 * M.spread Q - 2*c*M.inward Q V + M.spread V := by
  have h (x y z w : E) : c • x + z - (c • y + w) = c • (x-y) + (z-w) := by module
  simp only [Masses.spread, Masses.inward, Masses.relative, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd,h,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (V.2.1-V.1),real_inner_comm (V.2.2-V.2.1),real_inner_comm (V.2.2-V.1)]
  ring

theorem vanishing (h : M.spread V ≤ 0) : leftGap V = 0 ∧ rightGap V = 0 := by
  have hp := div_pos (mul_pos M.h₁ M.h₂) M.total_pos
  have hq := div_pos (mul_pos M.h₂ M.h₃) M.total_pos
  have hs := div_pos (mul_pos M.h₁ M.h₃) M.total_pos
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq] at h
  unfold leftGap rightGap
  have ht := mul_nonneg hs.le (sq_nonneg ‖V.2.2-V.1‖)
  constructor
  · by_contra hn
    linarith only [h,ht,mul_nonneg hq.le (sq_nonneg ‖V.2.2-V.2.1‖),
      mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  by_contra hn
  linarith only [h,ht,mul_nonneg hp.le (sq_nonneg ‖V.2.1-V.1‖),
    mul_pos hq (sq_pos_of_pos (norm_pos_iff.mpr hn))]

theorem equality_case (hi : 0 < M.spread Q) (hd : 0 < M.inward Q V)
    (h : M.spread Q * M.spread V ≤ (M.inward Q V)^2) : contracts Q V := by
  let c := M.inward Q V / M.spread Q
  have hz : M.spread (c • Q + V) ≤ 0 := by
    rw [residual]
    unfold c
    field_simp
    linarith only [h]
  obtain ⟨hl,hr⟩ := vanishing hz
  simp only [leftGap,rightGap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at hl hr
  refine ⟨c,div_pos hd hi,?_,?_⟩
  · unfold leftGap
    linear_combination (norm := module) hl
  unfold rightGap
  linear_combination (norm := module) hr

theorem contracts.kinetic {c : ℝ} (M : Masses)
    (h₁ : leftGap V = (-c) • leftGap Q) (h₂ : rightGap V = (-c) • rightGap Q) :
    M.spread V = c^2 * M.spread Q := by
  have h₃ : V.2.2-V.1 = (-c) • (Q.2.2-Q.1) := by rw [←gap_sum,←gap_sum,h₁,h₂,smul_add]
  unfold leftGap at h₁
  unfold rightGap at h₂
  simp only [Masses.spread,Masses.relative,h₁,h₂,h₃,real_inner_smul_right,real_inner_smul_left]
  ring

theorem contracts.unique {U : Bodies E} (hV : contracts Q V) (hU : contracts Q U)
    (hi : 0 < M.spread Q) (hb : M.center V = M.center U)
    (he : M.energyOf Q V = M.energyOf Q U) : V = U := by
  obtain ⟨c,hc,h₁,h₂⟩ := hV
  obtain ⟨d,hd,h₃,h₄⟩ := hU
  rw [Masses.energyOf,Masses.energyOf,contracts.kinetic M h₁ h₂,contracts.kinetic M h₃ h₄] at he
  have heq : c^2 = d^2 := mul_right_cancel₀ hi.ne' (by linarith only [he])
  have : c = d := by nlinarith only [hc,hd,heq]
  obtain ⟨F,_⟩ := M.exists_euler
  exact M.restore_eq F hb (by simp only [Gaps.project,h₁,h₂,h₃,h₄,this])

end Sundman

end ThreeBody
