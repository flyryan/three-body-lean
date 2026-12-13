module

public import ThreeBody.MinimumTime
public import ThreeBody.PhysicalShapeForce

/-! # A uniform lower bound on the force matrix at bounded diameter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

def pullFloor (M : Masses) (d : ℝ) := M.G*M.total / d^3

lemma pullFloor_pos (M : Masses) (hd : 0 < d) : 0 < pullFloor M d :=
  div_pos (mul_pos M.grav M.total_pos) (pow_pos hd _)

lemma force_floor (hf : M.Represents F) (ht : triangle Q)
    (hd : ‖distances Q‖ ≤ d) (x y : E) :
    pullFloor M d * (‖x‖^2+‖y‖^2) ≤
      (F.frame.force (F.project Q).1 (F.project Q).2).Q x y := by
  have hw {r a z : ℝ} (h : 0 < r) (ha : r ≤ d) (hh : 0 < a) (hz : 0 ≤ z) :
      F.k/d^3 * (a*z) ≤ F.k*a/r^3*z := by
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_pos F.hk hh).le
      (pow_pos h _) (pow_le_pow_left₀ h.le ha 3)) hz
  obtain ⟨h₁,h₂,h₃⟩ := Sundman.lengths (Sundman.ordinary_triangle M ht)
  simp only [distances,leftGap,rightGap,Prod.norm_def,max_le_iff,norm_norm] at hd
  simp only [Gaps.quadratic,Gaps.project,Gaps.ux,Gaps.wx,gap_sum]
  rw [pullFloor,← hf.2.2.2,← F.isometry x y,Gaps.metric,mul_add,mul_add]
  exact add_le_add (add_le_add (hw h₁ hd.1 F.hp (sq_nonneg _)) (hw h₂ hd.2.1 F.hq (sq_nonneg _)))
    (hw h₃ hd.2.2 F.hs (sq_nonneg _))

end ThreeBody.Release
