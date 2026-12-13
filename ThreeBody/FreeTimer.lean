module

public import ThreeBody.FreeMotion

/-! # A strict bound from energy and masses for noncollinear zero-spin motion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Sundman

def spanBound (M : Masses) (h : ℝ) := π*kappa M/(h*√h)

theorem span_double (M : Masses) (h : ℝ) : spanBound M h = 2*timeBound M h := by
  unfold spanBound timeBound
  ring

lemma span_finish {h k : ℝ} (hk : 0 < k) (hh : 0 < h) {b : ℝ}
    (ht : (k/h*√h)/(k/h)^2*T ≤ b) : T ≤ b*k/(h*√h) := by
  field_simp at ht ⊢
  linarith only [ht]

theorem trial_pair (hf : M.Represents F) (hq : triangle Q) {h : ℝ} (hh : 0 < h) :
    ∃ x y : E, F.frame.Regular x y ∧ F.frame.V x y = h ∧ ‖x‖^2+‖y‖^2 = (kappa M/h)^2 := by
  obtain ⟨Z,hz,he⟩ := hq.equilateral_exists
  have ho := ordinary_triangle M hz
  have hk := at_equilateral M ho he
  rw [M.binding_eq hf,M.spread_eq hf] at hk
  exact Brake.trial_normalize (regular_columns F ho) hh hk

namespace Stretch
variable (H : Stretch M T q v) {h : ℝ}
include H

lemma potential_lower (hf : M.Represents F) (he : M.energyOf (q 0) (v 0) = -h)
    (ht : t ∈ Ioo 0 T) :
    h ≤ F.frame.V (F.project (q t)).1 (F.project (q t)).2 := by
  have hb := (H.energy (Ioo_subset_Ico_self ht)).trans he
  rw [Masses.energyOf,M.binding_eq hf,M.spread_eq hf] at hb
  linarith only [hb,sq_nonneg ‖(F.project (v t)).1‖,sq_nonneg ‖(F.project (v t)).2‖]

variable (hs : NoSpin M (q 0) (v 0)) (hh : 0 < h) (he : M.energyOf (q 0) (v 0) = -h)
include hs hh he

theorem initial_angle (hf : M.Represents F) {x y : E}
    (hx : F.frame.Regular x y) (hv : F.frame.V x y = h)
    (hi : ‖x‖^2+‖y‖^2 = (kappa M/h)^2) :
    T ≤ (π/2+arctan (((massColumns F q v).tensor 0).Q x y / (kappa M/h*√h))) *
      kappa M/(h*√h) := by
  have hp := kappa_pos M
  refine span_finish hp hh (Brake.free_trial (H.fan hs hf) H.time
    (H.columns hf H.start) ((F.triangle_iff _).mpr (H.rank _ H.start)) hx
    (fun _ ht => H.potential_lower hf he ht) hv (by positivity) hi (by positivity) ?_)
  rw [mul_pow,sq_sqrt hh.le]

theorem span_lt : T < spanBound M h := by
  obtain ⟨F,hf⟩ := M.exists_euler
  obtain ⟨x,y,hx,hv,hi⟩ := trial_pair hf (H.rank _ H.start) hh
  apply (H.initial_angle hs hh he hf hx hv hi).trans_lt
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ (kappa_pos M)
  exact (add_lt_add_right (arctan_lt_pi_div_two _) _).trans_eq (by ring)

end Stretch

end ThreeBody.Release
