module

public import ThreeBody.UniformGain

/-! # A dimensionless exclusion factor depending only on the masses -/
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

namespace Spread
open Sundman

def weakest (M : Masses) :=
  min (M.m₁*M.m₂) (min (M.m₂*M.m₃) (M.m₁*M.m₃))

def massSum (M : Masses) := M.m₁*M.m₂+M.m₂*M.m₃+M.m₁*M.m₃

/-- The smallest pair product as a fraction of the sum of the three. -/
def portion (M : Masses) := weakest M / massSum M

def margin (M : Masses) := 1 + portion M^3/96

theorem portion_pos (M : Masses) : 0 < portion M := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold portion weakest massSum
  positivity

theorem margin_gt (M : Masses) : 1 < margin M :=
  lt_add_of_pos_right _ (div_pos (pow_pos (portion_pos M) _) (by norm_num))

lemma kappa_square (M : Masses) : kappa M^2 = M.G^2 * massSum M^3 / M.total := by
  have h₁ := M.total_pos
  have hs : weight M = massSum M / M.total := by
    unfold weight massSum
    rw [add_div,add_div]
  unfold kappa
  rw [mul_pow,sq_sqrt (Sundman.weight_pos M).le,hs]
  field_simp

lemma gap_formula (M : Masses) (h : ℝ) : gapBound M h = M.G * weakest M / h := by
  unfold gapBound weakest
  rw [mul_min_of_nonneg _ _ M.grav.le,mul_min_of_nonneg _ _ M.grav.le]
  simp only [mul_assoc]

lemma margin_identity (M : Masses) (hh : 0 < h) :
    h^2+h^5*minimumTime M h^2/(12*kappa M^2) = h^2*margin M := by
  have hs : 0 < massSum M := by
    have := M.h₁
    have := M.h₂
    have := M.h₃
    unfold massSum
    positivity
  have hg := M.grav
  have hw := M.total_pos
  rw [minimumTime,sq_sqrt (div_pos (pow_pos (half_pos (gapBound_pos M hh)) _)
    (mul_pos hg hw)).le,kappa_square,gap_formula]
  unfold margin portion
  field_simp
  ring

theorem end_floor (H : FirstContact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (hs : Hill.positive (distances (q T))) :
    h^2 * margin M ≤ Hill.potential M (distances (q T))^2 := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := distances_cont.continuousAt.tendsto.comp (end_tendsto H.time H.continuous)
  have hu := (Hill.potential_cont M hs).tendsto.comp hl
  rw [← margin_identity M hh]
  apply le_trans (b := h^2+h^5*T^2/(12*kappa M^2))
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (minimumTime_pos M hh).le (H.time_floor H.line hh he) 2)
      (pow_pos hh _).le) (by positivity))
  exact le_of_tendsto_of_tendsto
    ((((hi.pow 2).const_mul (h^5)).div_const (12*kappa M^2)).const_add (h^2))
    (hu.pow 2) (eventually_of_mem (Ioo_mem_nhdsLT H.time) fun _ ht =>
      uniform_gain H.toContact hh he ht)

end Spread

end ThreeBody.Release
