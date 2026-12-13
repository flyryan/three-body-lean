module

public import ThreeBody.TiltOrder

/-! # An explicit family at every admissible angle and scale ratio -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- A unit pair on the first axis. Body one is measured from its center of mass. -/
def ray (A : Axes E) (c : ℝ) := c • A.u + (√(1-c^2)) • A.w

def place (A : Axes E) (M : Masses) (e c : ℝ) : Bodies E :=
  ((M.m₃ / combined M) • A.u + e⁻¹ • ray A c, 0, A.u)

lemma ray_inner (A : Axes E) (c : ℝ) : ⟪A.u,ray A c⟫ = c := by
  simp [ray,inner_add_right,real_inner_smul_right,A.perp,A.hu]

lemma ray_norm (A : Axes E) (hc : |c| < 1) : ‖ray A c‖ = 1 := by
  have hh : 0 < 1-c^2 := by nlinarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2]
  have hx : ‖ray A c‖^2 = 1 := by
    rw [ray,norm_add_sq_real,norm_smul,norm_smul,A.hu,A.hw,
      real_inner_smul_left,real_inner_smul_right,A.perp,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one,sq_abs,sq_abs,sq_sqrt hh.le]
    ring
  nlinarith only [hx,norm_nonneg (ray A c)]

lemma placed_x (A : Axes E) (M : Masses) (e c : ℝ) : x (place A M e c) = A.u := by
  simp [x,rightGap,place]

lemma placed_y (A : Axes E) (M : Masses) (e c : ℝ) :
    y M (place A M e c) = (combined M * e⁻¹) • ray A c := by
  rw [y,placed_x]
  change combined M • (_+_-(0:E)) - M.m₃ • A.u = _
  rw [sub_zero,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ (combined_pos M).ne']
  abel

lemma placed (A : Axes E) (M : Masses) (he : 0 < e) (hc : |c| < 1) :
    triangle (place A M e c) ∧ ratio M (place A M e c) = e ∧
      cosine M (place A M e c) = c ∧ ‖x (place A M e c)‖ = 1 := by
  have hm := combined_pos M
  have hp := mul_pos hm (inv_pos.mpr he)
  have hx : 0 < 1-c^2 := by nlinarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2]
  have hh : 0 < area2 (x (place A M e c)) (y M (place A M e c)) := by
    rw [placed_x,placed_y,area2,A.hu,norm_smul,Real.norm_of_nonneg hp.le,ray_norm A hc,
      real_inner_smul_right,ray_inner]
    linarith only [mul_pos (sq_pos_of_pos hp) hx]
  rw [area_eq] at hh
  refine ⟨pos_of_mul_pos_right hh (sq_nonneg _),?_,?_,by rw [placed_x,A.hu]⟩
  · rw [ratio,radius,placed_x,placed_y,A.hu,norm_smul,Real.norm_of_nonneg hp.le,ray_norm A hc]
    field_simp
  rw [cosine,placed_x,placed_y,A.hu,norm_smul,Real.norm_of_nonneg hp.le,ray_norm A hc,
    real_inner_smul_right,ray_inner]
  field_simp

lemma place_cont (A : Axes E) (M : Masses) (e : ℝ) : Continuous (place A M e) := by
  unfold place ray
  fun_prop

theorem fixed_angle [CompleteSpace E] (A : Axes E) (M : Masses)
    {ε : ι → ℝ} (hp : ∀ i, 0 < ε i) (he : Tendsto ε L (𝓝 0)) (hc : |c| ∈ Ioo (0:ℝ) 1) :
    Outcome L M (fun i => place A M (ε i) c) c := by
  have hh (i) := placed A M (hp i) hc.2
  exact oblique M (fun i => (hh i).1) (he.congr (fun i => (hh i).2.1.symm))
    (tendsto_const_nhds.congr (fun i => (hh i).2.2.1.symm)) hc

end Far

end ThreeBody.Release
