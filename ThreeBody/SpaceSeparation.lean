module

public import ThreeBody.SpacePositions

/-! # Bounds at a short edge and formulas for all conjugate momenta -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma triangle_bound {u v w : U} (h : Q u + Q v + Q w = 0) :
    ‖w‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  have hh := norm_add_le (Q u) (Q v)
  rw [eq_neg_iff_add_eq_zero.mpr h,norm_neg,Q_norm,Q_norm,Q_norm] at hh
  exact hh

lemma Valid.triangles (H : Valid M e p) :
    r₁ p ≤ r₂ p + r₃ p ∧ r₂ p ≤ r₃ p + r₁ p ∧ r₃ p ≤ r₁ p + r₂ p := by
  have hc := H.closed
  unfold closure at hc
  exact ⟨triangle_bound (by rw [← hc]; abel),triangle_bound (by rw [← hc]; abel),
    triangle_bound hc⟩

lemma Valid.far₁ (H : Valid M e p) (ha : a ≤ R p) (h : r₁ p < a/4) :
    a/4 ≤ r₂ p ∧ a/4 ≤ r₃ p := by
  have ⟨h₁,h₂,h₃⟩ := H.triangles
  unfold R at ha
  constructor <;> linarith

lemma Valid.w₁_sq (H : Valid M e p) (hv : 0 < vol p) :
    ‖p.2.1‖^2 = 4 * r₁ p * ‖P₁ p‖^2 := by
  have h : ⟪J p.1.1,p.2.1⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.1) H.horizontal
  exact norm_horizontal ((vol_pos p).mp hv).1 h

lemma momentum₁ (M : Masses) (p : Phase) : M.m₁ • (vel M p).1 = P₃ p - P₁ p :=
  smul_inv_smul₀ M.h₁.ne' _

lemma Valid.far₂ (H : Valid M e p) (ha : a ≤ R p) (h : r₂ p < a/4) :
    a/4 ≤ r₃ p ∧ a/4 ≤ r₁ p := by
  have ⟨h₁,h₂,h₃⟩ := H.triangles
  unfold R at ha
  constructor <;> linarith

lemma Valid.w₂_sq (H : Valid M e p) (hv : 0 < vol p) :
    ‖p.2.2.1‖^2 = 4 * r₂ p * ‖P₂ p‖^2 := by
  have h : ⟪J p.1.2.1,p.2.2.1⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.2.1) H.horizontal
  exact norm_horizontal ((vol_pos p).mp hv).2.1 h

lemma momentum₂ (M : Masses) (p : Phase) : M.m₂ • (vel M p).2.1 = P₁ p - P₂ p :=
  smul_inv_smul₀ M.h₂.ne' _

lemma Valid.far₃ (H : Valid M e p) (ha : a ≤ R p) (h : r₃ p < a/4) :
    a/4 ≤ r₁ p ∧ a/4 ≤ r₂ p := by
  have ⟨h₁,h₂,h₃⟩ := H.triangles
  unfold R at ha
  constructor <;> linarith

lemma Valid.w₃_sq (H : Valid M e p) (hv : 0 < vol p) :
    ‖p.2.2.2‖^2 = 4 * r₃ p * ‖P₃ p‖^2 := by
  have h : ⟪J p.1.2.2,p.2.2.2⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.2.2) H.horizontal
  exact norm_horizontal ((vol_pos p).mp hv).2.2 h

lemma momentum₃ (M : Masses) (p : Phase) : M.m₃ • (vel M p).2.2 = P₂ p - P₃ p :=
  smul_inv_smul₀ M.h₃.ne' _

theorem vel_center (M : Masses) (p : Phase) : M.center (vel M p) = 0 := by
  rw [Masses.center,momentum₁,momentum₂,momentum₃]
  module

end ThreeBody.Space
