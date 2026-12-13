module

public import ThreeBody.SpaceReversal

/-! # The exact squared root speed at a binary encounter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma impact_rate {α c : ℝ} {w : U} (a b : ℝ) (D : E)
    (h : α * ‖w‖^2 / 8 - c = 0) :
    ‖X (α * a * b) D 0 w‖^2 = α * c / 2 * (a*b)^2 := by
  have hl : Lt 0 D = 0 := by
    change Ltmap 0 D = 0
    simp
  rw [X,hl,smul_zero,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← sub_eq_zero.mp h]
  ring

lemma reduced_mass {a b : ℝ} (G : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a⁻¹ + b⁻¹) * (G * a * b) = G * (a+b) := by
  field_simp
  ring

theorem Valid.X₁_sq (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) :
    ‖X₁ M p‖^2 = (M.G*(M.m₁+M.m₂)/2) * (r₂ p * r₃ p)^2 := by
  obtain ⟨hu,ha,hb,_⟩ := H.binary₁ hp hz
  have hk := H.energy
  simp only [K,vol,b₁_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  unfold d₁ at hd
  rw [X₁,hu,impact_rate _ _ _ hd,α₁,c₁,reduced_mass M.G M.h₁ M.h₂]

theorem Valid.X₂_sq (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) :
    ‖X₂ M p‖^2 = (M.G*(M.m₂+M.m₃)/2) * (r₃ p * r₁ p)^2 := by
  obtain ⟨hu,ha,hb,_⟩ := H.binary₂ hp hz
  have hk := H.energy
  simp only [K,vol,b₂_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  unfold d₂ at hd
  rw [X₂,hu,impact_rate _ _ _ hd,α₂,c₂,reduced_mass M.G M.h₂ M.h₃]

theorem Valid.X₃_sq (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) :
    ‖X₃ M p‖^2 = (M.G*(M.m₃+M.m₁)/2) * (r₁ p * r₂ p)^2 := by
  obtain ⟨hu,ha,hb,_⟩ := H.binary₃ hp hz
  have hk := H.energy
  simp only [K,vol,b₃_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  unfold d₃ at hd
  rw [X₃,hu,impact_rate _ _ _ hd,α₃,c₃,reduced_mass M.G M.h₃ M.h₁]

end ThreeBody.Space
