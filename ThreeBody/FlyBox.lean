module

public import ThreeBody.FlySpeed
public import ThreeBody.EscapeGlobal

/-! # A compact region for every finite segment of the escaping solution -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

open Metric

def speedLimit (p : Phase) := ‖speed p‖ + 1
def energyLimit (p : Phase) := |energy p| + speedLimit p^2
def region (p : Phase) (R : ℝ) : Set Phase :=
  (closedBall 0 10 ×ˢ closedBall 0 1 ×ˢ
   closedBall (outer p) (100 * speedLimit p * R) ×ˢ closedBall 0 (speedLimit p) ×ˢ
   closedBall 0 (energyLimit p)) ∩ {q | high q}

lemma speedLimit_pos (p : Phase) : 0 < speedLimit p := by unfold speedLimit; positivity

lemma region_compact (p : Phase) (R : ℝ) : IsCompact (region p R) := by
  have hc : Continuous height := Complex.imCLM.continuous.comp
    (show Continuous outer by unfold outer; fun_prop)
  have hl : Continuous length := by unfold length root; fun_prop
  have hh : IsClosed {p | high p} :=
    (isClosed_le continuous_const hc).inter (isClosed_le hl continuous_const)
  exact ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))))).inter_right hh

lemma region_clear (p : Phase) (R : ℝ) : region p R ⊆ domain := by
  intro q hq
  have hh : 0 < height q / 2 := by linarith only [hq.2.1]
  exact ⟨hh.trans_le (sides hq.2).1,hh.trans_le (sides hq.2).2⟩

namespace Run
variable {z : ℝ → Phase} (H : Run z T) (G : Leaving (z 0))
include H G

lemma root_bound (ht : t ∈ Icc 0 T) : ‖root (z t)‖ ≤ 10 := by
  have h : ‖root (z t)‖^2 ≤ 100 := (H.far G ht).2
  nlinarith only [h]

lemma outer_bound (ht : t ∈ Icc 0 T) :
    ‖outer (z t) - outer (z 0)‖ ≤ 100 * speedLimit (z 0) * t := by
  have hw (s : ℝ) (hs : s ∈ Ico 0 T) :
      ‖length (z s) • speed (z s)‖ ≤ 100 * speedLimit (z 0) := by
    have hi := Ico_subset_Icc_self hs
    rw [norm_smul,Real.norm_of_nonneg (length_nn _)]
    exact mul_le_mul (H.far G hi).2 (H.velocity_bound G hi) (norm_nonneg _) (by norm_num)
  have ho : ContinuousOn (outer ∘ z) (Icc 0 T) :=
    fun _ hi => (H.dy hi).continuousAt.continuousWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment ho
    (fun s h => (H.dy (Ico_subset_Icc_self h)).hasDerivWithinAt) hw t ht
  rwa [sub_zero] at hh

theorem region_bound {R : ℝ} (ht : 0 ≤ T) (hb : T ≤ R) :
    z T ∈ region (z 0) R := by
  have hi := right_mem_Icc.mpr ht
  refine ⟨⟨?_,?_,?_,?_,?_⟩,H.far G hi⟩
  · rw [mem_closedBall,dist_zero_right]; exact H.root_bound G hi
  · rw [mem_closedBall,dist_zero_right]; exact H.rate_bound G hi
  · rw [mem_closedBall,dist_eq_norm_sub]
    exact (H.outer_bound G hi).trans (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (by norm_num) (speedLimit_pos _).le))
  · rw [mem_closedBall,dist_zero_right]; exact H.velocity_bound G hi
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact H.energy_bound G hi

end Run

theorem Leaving.extends_forever {p : Phase} (G : Leaving p) :
    ∃ z, z 0 = p ∧ Future z := by
  have K (R : ℝ) (_ : 0 < R) : ∃ s : Set Phase, IsCompact s ∧ s ⊆ domain ∧
      ∀ {T} {z : ℝ → Phase}, 0 ≤ T → T ≤ R → z 0 = p → Run z T → z T ∈ s := by
    refine ⟨region p R,region_compact _ _,region_clear _ _,?_⟩
    intro T z ht hb hz H
    subst p
    exact H.region_bound G ht hb
  obtain ⟨z,hz,hh⟩ := global_flow domain_open field_regular G.valid K
  exact ⟨z,hz,fun t ht => hh t ht t (right_mem_Icc.mpr ht)⟩

end ThreeBody.Release.Escape.Lift
