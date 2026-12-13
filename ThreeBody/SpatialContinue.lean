module

public import ThreeBody.SpatialBounds

/-! # Global existence for each sign of the rescaled spatial field -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

open Metric

def region : Set Phase := {p | 0 < R p}

lemma region_open : IsOpen region := isOpen_lt continuous_const R_continuous

lemma trapping (hz : FlowPiece (along M e k) (· ∈ region) T z) (hk : ‖k‖ ≤ 1)
    (ht : 0 ≤ T) (ha : T ≤ a) :
    z T ∈ closedBall (z 0) a ∩ {q | ((R (z 0))⁻¹+a)⁻¹ ≤ R q} := by
  constructor
  · rw [mem_closedBall,dist_eq_norm_sub]
    exact (unit_variation ht (fun s hs => (hz s hs).2)
      (fun s _ => along_le _ _ hk (z s))).trans ha
  have hb : ‖(R (z T))⁻¹ - (R (z 0))⁻¹‖ ≤ T := by
    apply unit_variation (g := fun s => k * (β M e (z s) * leak M e (z s))) ht
    · exact fun s hs => along_leak (hz s hs).2 (hz s hs).1
    intro s _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans (leak_le _ _ _)
  have ht' : 0 < R (z T) := (hz _ (right_mem_Icc.mpr ht)).1
  have h₀ : 0 < R (z 0) := (hz _ (left_mem_Icc.mpr ht)).1
  have hp := add_pos_of_pos_of_nonneg (inv_pos.mpr h₀) (ht.trans ha)
  rw [Real.norm_eq_abs] at hb
  exact (inv_le_comm₀ hp ht').mpr (by linarith only [le_abs_self ((R (z T))⁻¹ -
    (R (z 0))⁻¹),hb,ha])

theorem forward (M : Masses) (e : ℝ) (hp : 0 < R p) (hk : ‖k‖ ≤ 1) :
    ∃ z : ℝ → Phase, z 0 = p ∧ ∀ t ≥ 0, 0 < R (z t) ∧ HasDerivAt z (along M e k (z t)) t := by
  have hh (a : ℝ) (ha : 0 < a) : ∃ K : Set Phase, IsCompact K ∧ K ⊆ region ∧
      ∀ {T : ℝ} {z : ℝ → Phase}, 0 ≤ T → T ≤ a → z 0 = p →
        FlowPiece (along M e k) (· ∈ region) T z → z T ∈ K := by
    refine ⟨closedBall p a ∩ {q | ((R p)⁻¹+a)⁻¹ ≤ R q},
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const R_continuous),?_,?_⟩
    · exact fun _ hq => (inv_pos.mpr (add_pos (inv_pos.mpr hp) ha)).trans_le hq.2
    intro t z ht hb h₀ hz
    rw [← h₀]
    exact trapping hz hk ht hb
  obtain ⟨z,h₀,hz⟩ := Escape.global_flow region_open
    (fun _ h => along_smooth M e k h) hp hh
  exact ⟨z,h₀,fun t ht => hz t ht t (right_mem_Icc.mpr ht)⟩

end ThreeBody.Space
