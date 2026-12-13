module

public import ThreeBody.SpaceBinary
public import ThreeBody.SpaceEnergy

/-! # The regularized and physical energy equations agree off collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma mass_norm {m : ℝ} (hm : 0 < m) (x : E) :
    m * ‖m⁻¹ • x‖^2 = m⁻¹ * ‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

lemma vel_spread (M : Masses) (p : Phase) :
    M.spread (vel M p) =
      α₁ M * ‖P₁ p‖^2 + α₂ M * ‖P₂ p‖^2 + α₃ M * ‖P₃ p‖^2 -
      2*M.m₂⁻¹ * ⟪P₁ p,P₂ p⟫ - 2*M.m₃⁻¹ * ⟪P₂ p,P₃ p⟫ - 2*M.m₁⁻¹ * ⟪P₃ p,P₁ p⟫ := by
  have h := M.centered_formula (vel M p)
  rw [vel_center,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  rw [h,vel,fromP,mass_norm M.h₁,mass_norm M.h₂,mass_norm M.h₃]
  simp only [norm_sub_sq_real,α₁,α₂,α₃]
  ring

def edgePotential (M : Masses) (p : Phase) :=
  c₁ M / r₁ p + c₂ M / r₂ p + c₃ M / r₃ p

lemma edge_product (M : Masses) (hv : 0 < vol p) :
    vol p * edgePotential M p =
      r₂ p*r₃ p*c₁ M + r₃ p*r₁ p*c₂ M + r₁ p*r₂ p*c₃ M := by
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  unfold edgePotential vol
  field_simp

lemma K_ordinary (M : Masses) (e : ℝ) (hv : 0 < vol p) (hf : fiber p = 0) :
    K M e p = vol p * (M.spread (vel M p)/2 - edgePotential M p - e) := by
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  have n₁ : ‖p.2.1‖^2 = 4 * r₁ p * ‖P₁ p‖^2 :=
    norm_horizontal h₁ (congrArg (fun x : Bodies ℝ => x.1) hf)
  have n₂ : ‖p.2.2.1‖^2 = 4 * r₂ p * ‖P₂ p‖^2 :=
    norm_horizontal h₂ (congrArg (fun x : Bodies ℝ => x.2.1) hf)
  have n₃ : ‖p.2.2.2‖^2 = 4 * r₃ p * ‖P₃ p‖^2 :=
    norm_horizontal h₃ (congrArg (fun x : Bodies ℝ => x.2.2) hf)
  rw [mul_sub,mul_sub,edge_product M hv,vel_spread,K,d₁,d₂,d₃,n₁,n₂,n₃]
  rw [b₁_eq,b₂_eq,b₃_eq]
  simp only [real_inner_smul_left,real_inner_smul_right,vol]
  ring

lemma Valid.edgePotential_eq (H : Valid M e p) :
    edgePotential M p = M.binding (pos M p) := by
  have a := H.edges.1
  have b := H.edges.2.1
  unfold leftGap at a
  unfold rightGap at b
  rw [Masses.binding,a,b,H.back,norm_neg,Q_norm,Q_norm,Q_norm]
  unfold edgePotential c₁ c₂ c₃ r₁ r₂ r₃
  ring

theorem Valid.energyOf (H : Valid M e p) (hv : 0 < vol p) :
    M.energyOf (pos M p) (vel M p) = e := by
  have he := H.energy
  rw [K_ordinary M e hv H.horizontal,H.edgePotential_eq] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hv.ne')

end ThreeBody.Space
