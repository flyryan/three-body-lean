module

public import ThreeBody.SpatialSphere
public import ThreeBody.SpaceFieldLip
public import ThreeBody.SpaceSeparation

/-! # Arithmetic constants for a lower bound on the physical clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

def strength (M : Masses) (b : ℝ) : ℝ :=
  min (c₁ M) (min (c₂ M) (c₃ M)) * b^5 / 8

def radius (M : Masses) (e b : ℝ) : ℝ :=
  let P := fieldWeight M e
  let L := strength M b
  min (b/(1024*P)) (L/(131072*(P+L)^2))

def gain (M : Masses) (b : ℝ) : ℝ := (b/8)^3 * (strength M b/16)^2 / 4

lemma strength_pos (M : Masses) (hb : 0 < b) : 0 < strength M b := by
  have h := lt_min (strength₁_pos M) (lt_min (strength₂_pos M) (strength₃_pos M))
  exact div_pos (mul_pos h (pow_pos hb 5)) (by norm_num)

theorem gain_pos (M : Masses) (hb : 0 < b) : 0 < gain M b := by
  have h := strength_pos M hb
  unfold gain
  positivity

theorem radius_pos (M : Masses) (e : ℝ) (hb : 0 < b) : 0 < radius M e b := by
  have hp := fieldWeight_pos M e
  have hl := strength_pos M hb
  simp only [radius]
  positivity

lemma radius_large (hr : t ≤ radius M e b) :
    1024 * fieldWeight M e * t ≤ b := by
  have hp := fieldWeight_pos M e
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hr.trans (min_le_left _ _))

lemma radius_small (hb : 0 < b) (hr : t ≤ radius M e b) :
    131072 * (fieldWeight M e + strength M b)^2 * t ≤ strength M b := by
  have hp := fieldWeight_pos M e
  have hl := strength_pos M hb
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hr.trans (min_le_right _ _))

lemma norm_major {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {f : Sphere → F} (h : Major d a f) (hv : ‖v‖ ≤ 1) : ‖f v‖ ≤ a := by
  obtain ⟨A,hA,hf⟩ := h
  rw [← hf]
  refine (A.le_opNorm _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans hA

lemma field_bound (M : Masses) (e : ℝ) (hv : ‖v‖ ≤ 1) :
    ‖sphereField M e v‖ ≤ 51 * fieldWeight M e := by
  rw [sphere_split]
  exact ((norm_add_le _ _).trans
    (add_le_add (norm_major (budget_outer M e) hv)
      (norm_major (budget_normal M e) hv))).trans_eq (by ring)

end Meter

end ThreeBody.Space
