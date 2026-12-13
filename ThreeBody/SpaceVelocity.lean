module

public import ThreeBody.SpacePlacement
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Derivative of the three physical positions in the lifted clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma projection₁ (M : Masses) (p : Phase) :
    (2:ℝ) • L p.1.1 (X₁ M p) = vol p • ((vel M p).2.1 - (vel M p).1) := by
  rw [X₁,edge_X]
  change (α₁ M * r₂ p * r₃ p) • b₁ p + r₁ p • D₁ M p = _
  simp only [D₁,b₁_eq,b₂_eq,b₃_eq,vel,fromP,α₁,vol]
  module

lemma projection₂ (M : Masses) (p : Phase) :
    (2:ℝ) • L p.1.2.1 (X₂ M p) = vol p • ((vel M p).2.2 - (vel M p).2.1) := by
  rw [X₂,edge_X]
  change (α₂ M * r₃ p * r₁ p) • b₂ p + r₂ p • D₂ M p = _
  simp only [D₂,b₁_eq,b₂_eq,b₃_eq,vel,fromP,α₂,vol]
  module

lemma projection₃ (M : Masses) (p : Phase) :
    (2:ℝ) • L p.1.2.2 (X₃ M p) = vol p • ((vel M p).1 - (vel M p).2.2) := by
  rw [X₃,edge_X]
  change (α₃ M * r₁ p * r₂ p) • b₃ p + r₃ p • D₃ M p = _
  simp only [D₃,b₁_eq,b₂_eq,b₃_eq,vel,fromP,α₃,vol]
  module

theorem pos_rate (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => pos M (z s)) ((k * vol (z t)) • vel M (z t)) t := by
  have h₁ := Q_deriv (flow₁ hz).1
  have h₃ := Q_deriv (flow₃ hz).1
  rw [projection₁,← mul_smul] at h₁
  rw [projection₃,← mul_smul] at h₃
  have h := centered_deriv M (HasDerivAt.prodMk (hasDerivAt_const t (0:E)) (HasDerivAt.prodMk h₁ h₃.neg))
  have hh (a : ℝ) (v : Bodies E) (hv : M.center v = 0) :
      centered M (0,a • (v.2.1-v.1),-(a • (v.1-v.2.2))) = a • v := by
    calc
      _ = centered M (a • (0,v.2.1-v.1,-(v.1-v.2.2))) := by
        simp only [Prod.smul_mk,smul_zero,smul_neg]
      _ = a • v := by rw [centered_smul,anchor,centered_id hv]
  rw [hh _ _ (vel_center M (z t))] at h
  exact h

theorem Valid.pos_deriv (_H : Valid M e (z t)) (_hv : 0 < vol (z t))
    (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => pos M (z s)) ((k * vol (z t)) • vel M (z t)) t :=
  pos_rate hz

end ThreeBody.Space
