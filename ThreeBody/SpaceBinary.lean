module

public import ThreeBody.SpaceSeparation

/-! # Only one edge can vanish and its root then moves -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma binary_X {h c : ℝ} {w : U} (hh : 0 < h) (hc : 0 < c)
    (hk : h * ‖w‖^2 / 8 - c = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (D : E) :
    X (h*a*b) D 0 w ≠ 0 := by
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,norm_zero] at hk
    linarith
  have hl : Lt 0 D = 0 := by
    change Ltmap 0 D = 0
    simp
  rw [X,hl,smul_zero,add_zero]
  exact smul_ne_zero (by positivity : h*a*b/4 ≠ 0) hw

lemma Valid.binary₁ (H : Valid M e p) (hp : 0 < R p) (h : r₁ p = 0) :
    p.1.1 = 0 ∧ 0 < r₂ p ∧ 0 < r₃ p ∧ (field M e p).1.1 ≠ 0 := by
  obtain ⟨a,b⟩ := H.far₁ (le_refl (R p)) (by rw [h]; positivity)
  have ha := lt_of_lt_of_le (by positivity : 0 < R p / 4) a
  have hb := lt_of_lt_of_le (by positivity : 0 < R p / 4) b
  have hu := (r₁_eq p).mp h
  have hk := H.energy
  simp only [K,vol,b₁_eq,h,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  refine ⟨hu,ha,hb,?_⟩
  change X₁ M p ≠ 0
  rw [X₁,hu]
  exact binary_X (add_pos (inv_pos.mpr M.h₁) (inv_pos.mpr M.h₂))
    (mul_pos (mul_pos M.grav M.h₁) M.h₂) hd _ _ ha hb _

lemma Valid.binary₂ (H : Valid M e p) (hp : 0 < R p) (h : r₂ p = 0) :
    p.1.2.1 = 0 ∧ 0 < r₃ p ∧ 0 < r₁ p ∧ (field M e p).1.2.1 ≠ 0 := by
  obtain ⟨a,b⟩ := H.far₂ (le_refl (R p)) (by rw [h]; positivity)
  have ha := lt_of_lt_of_le (by positivity : 0 < R p / 4) a
  have hb := lt_of_lt_of_le (by positivity : 0 < R p / 4) b
  have hu := (r₂_eq p).mp h
  have hk := H.energy
  simp only [K,vol,b₂_eq,h,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  refine ⟨hu,ha,hb,?_⟩
  change X₂ M p ≠ 0
  rw [X₂,hu]
  exact binary_X (add_pos (inv_pos.mpr M.h₂) (inv_pos.mpr M.h₃))
    (mul_pos (mul_pos M.grav M.h₂) M.h₃) hd _ _ ha hb _

lemma Valid.binary₃ (H : Valid M e p) (hp : 0 < R p) (h : r₃ p = 0) :
    p.1.2.2 = 0 ∧ 0 < r₁ p ∧ 0 < r₂ p ∧ (field M e p).1.2.2 ≠ 0 := by
  obtain ⟨a,b⟩ := H.far₃ (le_refl (R p)) (by rw [h]; positivity)
  have ha := lt_of_lt_of_le (by positivity : 0 < R p / 4) a
  have hb := lt_of_lt_of_le (by positivity : 0 < R p / 4) b
  have hu := (r₃_eq p).mp h
  have hk := H.energy
  simp only [K,vol,b₃_eq,h,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,zero_add,sub_zero] at hk
  have hd := (mul_eq_zero.mp hk).resolve_left (mul_pos ha hb).ne'
  refine ⟨hu,ha,hb,?_⟩
  change X₃ M p ≠ 0
  rw [X₃,hu]
  exact binary_X (add_pos (inv_pos.mpr M.h₃) (inv_pos.mpr M.h₁))
    (mul_pos (mul_pos M.grav M.h₃) M.h₁) hd _ _ ha hb _

theorem Valid.binary (H : Valid M e p) (hp : 0 < R p) (hv : vol p = 0) :
    (p.1.1 = 0 ∧ 0 < r₂ p ∧ 0 < r₃ p ∧ (field M e p).1.1 ≠ 0) ∨
    (p.1.2.1 = 0 ∧ 0 < r₃ p ∧ 0 < r₁ p ∧ (field M e p).1.2.1 ≠ 0) ∨
    (p.1.2.2 = 0 ∧ 0 < r₁ p ∧ 0 < r₂ p ∧ (field M e p).1.2.2 ≠ 0) := by
  rcases (mul_eq_zero.mp hv) with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact .inl (H.binary₁ hp h)
    · exact .inr (.inl (H.binary₂ hp h))
  exact .inr (.inr (H.binary₃ hp h))

end ThreeBody.Space
