module

public import ThreeBody.SpaceRay

/-! # Energy fixes the length of the momentum at a collapsed edge -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma zero_fiber (w : U) : ⟪J 0,w⟫ = 0 := by
  change ⟪Jmap 0,w⟫ = 0
  rw [map_zero,inner_zero_left]

lemma zero_B (w : U) : B 0 w = 0 := by
  change (1/2:ℝ) • Lmap 0 w = 0
  simp

lemma zero_P (w : U) : P 0 w = 0 := by simp [P]

lemma impact_coefficient {α c : ℝ} (ha : 0 < α) (w : U) :
    α * ‖w‖^2/8 - c = 0 ↔ ‖w‖^2 = 8*c/α := by
  rw [sub_eq_zero,div_eq_iff (by norm_num : (8:ℝ) ≠ 0),eq_div_iff ha.ne',mul_comm α,
    mul_comm c]

lemma α₁_pos (M : Masses) : 0 < α₁ M := add_pos (inv_pos.mpr M.h₁) (inv_pos.mpr M.h₂)
lemma c₁_pos (M : Masses) : 0 < c₁ M := mul_pos (mul_pos M.grav M.h₁) M.h₂

lemma K_at₁ (M : Masses) (e : ℝ) (hz : r₁ p = 0) :
    K M e p = r₂ p * r₃ p * d₁ M p := by
  simp only [K,vol,b₁_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,sub_zero]

lemma Valid.impact₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) :
    ‖p.2.1‖^2 = 8*c₁ M/α₁ M := by
  obtain ⟨_,ha,hb,_⟩ := H.binary₁ hp hz
  have he := H.energy
  rw [K_at₁ _ _ hz] at he
  exact (impact_coefficient (α₁_pos M) _).mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos ha hb).ne')

lemma Valid.moving₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) :
    0 < ‖p.2.1‖^2 := by
  rw [H.impact₁ hp hz]
  exact div_pos (mul_pos (by norm_num) (c₁_pos _)) (α₁_pos _)

theorem Valid.ray₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) : ‖ray p.2.1‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₁ hp hz)))

lemma α₂_pos (M : Masses) : 0 < α₂ M := add_pos (inv_pos.mpr M.h₂) (inv_pos.mpr M.h₃)
lemma c₂_pos (M : Masses) : 0 < c₂ M := mul_pos (mul_pos M.grav M.h₂) M.h₃

lemma K_at₂ (M : Masses) (e : ℝ) (hz : r₂ p = 0) :
    K M e p = r₃ p * r₁ p * d₂ M p := by
  simp only [K,vol,b₂_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero]

lemma Valid.impact₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) :
    ‖p.2.2.1‖^2 = 8*c₂ M/α₂ M := by
  obtain ⟨_,ha,hb,_⟩ := H.binary₂ hp hz
  have he := H.energy
  rw [K_at₂ _ _ hz] at he
  exact (impact_coefficient (α₂_pos M) _).mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos ha hb).ne')

lemma Valid.moving₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) :
    0 < ‖p.2.2.1‖^2 := by
  rw [H.impact₂ hp hz]
  exact div_pos (mul_pos (by norm_num) (c₂_pos _)) (α₂_pos _)

theorem Valid.ray₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) : ‖ray p.2.2.1‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₂ hp hz)))

lemma α₃_pos (M : Masses) : 0 < α₃ M := add_pos (inv_pos.mpr M.h₃) (inv_pos.mpr M.h₁)
lemma c₃_pos (M : Masses) : 0 < c₃ M := mul_pos (mul_pos M.grav M.h₃) M.h₁

lemma K_at₃ (M : Masses) (e : ℝ) (hz : r₃ p = 0) :
    K M e p = r₁ p * r₂ p * d₃ M p := by
  simp only [K,vol,b₃_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero]

lemma Valid.impact₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) :
    ‖p.2.2.2‖^2 = 8*c₃ M/α₃ M := by
  obtain ⟨_,ha,hb,_⟩ := H.binary₃ hp hz
  have he := H.energy
  rw [K_at₃ _ _ hz] at he
  exact (impact_coefficient (α₃_pos M) _).mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos ha hb).ne')

lemma Valid.moving₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) :
    0 < ‖p.2.2.2‖^2 := by
  rw [H.impact₃ hp hz]
  exact div_pos (mul_pos (by norm_num) (c₃_pos _)) (α₃_pos _)

theorem Valid.ray₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) : ‖ray p.2.2.2‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₃ hp hz)))


end ThreeBody.Space
