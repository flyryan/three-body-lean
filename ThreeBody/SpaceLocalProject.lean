module

public import ThreeBody.SpaceLocalClock
public import ThreeBody.SpaceSearchPositions

/-! # A finite rational position test with independent mass ratio errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

variable {v : Point} {y₂ y₃ d : ℚ}

def small (k : ℕ) (d height ε : ℚ) :=
  decide (d < 1 ∧ 2*d < height ∧ 32*d + 8*Search.noise k*height < ε*height^3)

/-- Use the already proved mass error bound for a constant rational
observation. The auxiliary sum has a single term. -/
lemma fractions (hw : Search.FractionsAt M k y₂ y₃) (hh : 0 < v.real.2.2)
    (hv : ‖v.real‖ ≤ 2) :
    ‖projected M v.real - Search.realize (v.positions y₂ y₃)‖ ≤
      8*(Search.noise k:ℝ)/v.real.2.2^2 := by
  let o : Search.Oracle := ⟨fun _ => 0, fun _ _ => output v.data⟩
  let box : Search.Box := ⟨0,0,1,k⟩
  have hm : Search.midVector o box = output v.data := by
    funext i
    simp [Search.midVector,Search.value,o,box]
  have he : (Search.high o box:ℝ) = v.real.2.2 := by
    rw [Search.high,hm]
    exact v.real_height.symm
  have hp : ‖Search.rawPhase (Search.lift (Search.midVector o box))‖ ≤ 2 / (Search.high o box:ℝ) := by
    rw [he,hm]
    change ‖v.real.2.2⁻¹ • v.real.1‖ ≤ 2 / v.real.2.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_fst_le _).trans hv) hh.le
  have h := Search.fractions_error (b := box) hw o hp
  rw [Search.positions,hm,he] at h
  exact h

theorem project_ok (hw : Search.FractionsAt M k y₂ y₃) (ha : ‖A‖ ≤ 1)
    (h : ‖A - v.real‖ ≤ (d:ℝ)) (hs : small k d v.data.2.2 ε = true) :
    ‖projected M A - Search.realize (v.positions y₂ y₃)‖ < (ε:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hs
  have hd : (d:ℝ) < 1 := by exact_mod_cast h₁
  have hp : 2*(d:ℝ) < v.real.2.2 := by rw [v.real_height]; exact_mod_cast h₂
  have ht : 32*(d:ℝ) + 8*(Search.noise k:ℝ)*v.real.2.2 < ε*v.real.2.2^3 := by
    rw [v.real_height]
    exact_mod_cast h₃
  have hh : 0 < v.real.2.2 := by linarith only [hp,h,norm_nonneg (A-v.real)]
  have hv : ‖v.real‖ ≤ 2 := by
    have he := norm_le_norm_sub_add v.real A
    rw [norm_sub_rev] at he
    linarith only [he,h,hd,ha]
  refine lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ (projected M v.real) _).trans
    (add_le_add (projected_error M ha h hd hp) (fractions hw hh hv))) ?_
  exact lt_of_eq_of_lt (by field_simp) ((div_lt_iff₀ (pow_pos hh 3)).mpr ht)

end Local

end ThreeBody.Space
