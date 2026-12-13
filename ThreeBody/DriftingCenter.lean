module

public import ThreeBody.KineticCeiling

/-! # Displacement of the center of mass for a freely moving system -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma center_sub (M : Masses) (Q V : Bodies E) : M.center (Q-V) = M.center Q-M.center V := by
  simp only [Masses.center,Prod.fst_sub,Prod.snd_sub]
  module

lemma speed_with_center (M : Masses) (V : Bodies E) :
    leastMass M * ‖V‖^2 ≤ M.spread V + M.total * ‖M.center V‖^2 := by
  rw [M.centered_formula,Prod.norm_def,Prod.norm_def]
  have h₁ := mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)
  have h₂ := mul_nonneg M.h₂.le (sq_nonneg ‖V.2.1‖)
  have h₃ := mul_nonneg M.h₃.le (sq_nonneg ‖V.2.2‖)
  have hw : leastMass M ≤ M.m₂ ∧ leastMass M ≤ M.m₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  rcases le_total ‖V.1‖ (max ‖V.2.1‖ ‖V.2.2‖) with h|h
  · rw [max_eq_right h]
    rcases le_total ‖V.2.1‖ ‖V.2.2‖ with w|w
    · rw [max_eq_right w]
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hw.2 (sq_nonneg ‖V.2.2‖)]
    rw [max_eq_left w]
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hw.1 (sq_nonneg ‖V.2.1‖)]
  rw [max_eq_left h]
  have hw₁ : leastMass M ≤ M.m₁ := min_le_left _ _
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hw₁ (sq_nonneg ‖V.1‖)]

namespace Stretch
variable (H : Stretch M T q v)
include H

theorem center_rate (ht : t ∈ Ico 0 T) : M.center (v t) = M.center (v 0) := by
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    have hh := M.center_deriv (H.newton s hs)
    rwa [M.center_accel] at hh
  exact constant_of_has_deriv_right_zero (f := fun u => M.center (v u))
    (a := 0) (b := t) (fun s hs => (hd s (earlier ht hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (earlier ht (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    t (right_mem_Icc.mpr ht.1)

theorem center_line (ht : t ∈ Ico 0 T) :
    M.center (q t) = M.center (q 0)+t • M.center (v 0) := by
  let f := fun u => M.center (q u)-u • M.center (v 0)
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt f 0 s := by
    have hh := M.center_deriv (H.speed s hs)
    rw [H.center_rate hs] at hh
    simpa only [one_smul,sub_self] using! (hh.sub ((hasDerivAt_id' s).smul_const (M.center (v 0))))
  have he := constant_of_has_deriv_right_zero (f := f)
    (a := 0) (b := t) (fun s hs => (hd s (earlier ht hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (earlier ht (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    t (right_mem_Icc.mpr ht.1)
  simpa only [f,zero_smul,sub_zero,sub_eq_iff_eq_add] using he

theorem center_between {a b : ℝ} (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T) :
    M.center (q b-q a) = (b-a) • M.center (v 0) := by
  rw [center_sub,H.center_line hb,H.center_line ha,add_sub_add_left_eq_sub,sub_smul]

end Stretch

end ThreeBody.Release
