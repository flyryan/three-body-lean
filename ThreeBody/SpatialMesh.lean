module

public import ThreeBody.SpatialNearest

/-! # A rational grid with room on both sides of the desired time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

def spacing (n : ℕ) := (n:ℝ)⁻¹

def left (n k : ℕ) : ℚ := ((k:ℚ)-1) / n - 1/2
def right (n k : ℕ) : ℚ := ((k:ℚ)+2) / n - 1/2

lemma spacing_pos {n : ℕ} (hn : 0 < n) : 0 < spacing n := by
  unfold spacing
  positivity

lemma neighbours (hu : |u| < 1/3) {n : ℕ} (hn : 0 < n)
    (hh : spacing n < 1/12) :
    ∃ k ≤ n, (left n k:ℝ) + spacing n ≤ u ∧ u + spacing n ≤ (right n k:ℝ) ∧
      (right n k:ℝ) - (left n k:ℝ) = 3 * spacing n ∧
      edgeBound (left n k) (right n k) ≤ 1/2 := by
  let k : ℕ := ⌊(u+1/2) * n⌋₊
  have h := spacing_pos hn
  obtain ⟨hu₁,hu₂⟩ := abs_lt.mp hu
  have hk : (k:ℝ) ≤ (u+1/2)*n :=
    Nat.floor_le (mul_nonneg (by linarith only [hu₁]) (by positivity))
  have hk' : (u+1/2)*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk₀ : (k:ℝ) ≤ n :=
    hk.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hu₂]))
  have a := mul_le_mul_of_nonneg_right hk h.le
  have b := mul_lt_mul_of_pos_right hk' h
  have id : (n:ℝ) * spacing n = 1 := mul_inv_cancel₀ (by positivity)
  rw [mul_assoc,id,mul_one] at a b
  have hl : (left n k:ℝ) = ((k:ℝ)-1)*spacing n - 1/2 := by
    simp [left,spacing,div_eq_mul_inv]
  have hr : (right n k:ℝ) = ((k:ℝ)+2)*spacing n - 1/2 := by
    simp [right,spacing,div_eq_mul_inv]
  refine ⟨k,by exact_mod_cast hk₀,?_,?_,?_,?_⟩
  · linarith only [hl,a]
  · linarith only [hr,b]
  · rw [hl,hr]
    ring
  exact max_le (abs_le.mpr ⟨by linarith only [hl,b,hh,hu₁],
    by linarith only [a,hl,h,hu₂]⟩) (abs_le.mpr ⟨by linarith only [hr,b,h,hu₁],
    by linarith only [hr,a,hh,hu₂]⟩)

end Horizon

end ThreeBody.Space
