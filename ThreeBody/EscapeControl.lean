module

public import ThreeBody.EscapeSet

/-! # Comparison of two flow segments ending at possibly different times -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {F : E → E} {O K : Set E} {T S R : ℝ} {z w : ℝ → E}
variable {κ : NNReal} {v : ℝ}

lemma piece_cont (hz : FlowPiece F (· ∈ K) T z) : ContinuousOn z (Icc 0 T) :=
  fun t ht => (hz t ht).2.continuousAt.continuousWithinAt

/-- The shared-time estimate only needs a Lipschitz bound on the common
set of states, which may have several components. -/
lemma same_time (hF : LipschitzOnWith κ F K) (hT : 0 ≤ T)
    (hz : FlowPiece F (· ∈ K) T z) (hw : FlowPiece F (· ∈ K) T w) :
    dist (z T) (w T) ≤ dist (z 0) (w 0) * exp (κ * T) := by
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => K)
    (fun _ _ => hF) (piece_cont hz)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).1) (piece_cont hw)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).1)
    (le_refl (dist (z 0) (w 0))) T (right_mem_Icc.mpr hT)
  rwa [sub_zero] at h

lemma shift_time (hv : ∀ x ∈ K, ‖F x‖ ≤ v)
    (hz : FlowPiece F (· ∈ K) S z) (ht : T ∈ Icc 0 S) :
    dist (z T) (z S) ≤ v * dist T S := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := z) (f' := fun x => F (z x)) (fun t ht => (hz t ht).2.hasDerivWithinAt)
    (fun t ht => hv _ (hz t ht).1) (convex_Icc 0 S)
    (right_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [dist_eq_norm] using h

lemma compare_ordered (hF : LipschitzOnWith κ F K) (hv : ∀ x ∈ K, ‖F x‖ ≤ v)
    (hv0 : 0 ≤ v) (hT : 0 ≤ T) (ht : T ≤ S) (hS : S ≤ R)
    (hz : FlowPiece F (· ∈ K) T z) (hw : FlowPiece F (· ∈ K) S w) :
    dist (z T) (w S) ≤ (exp (κ * R)+v) * dist (z 0,T) (w 0,S) := by
  have h₁ := same_time hF hT hz (hw.prefix ht)
  have h₂ := shift_time hv hw (show T ∈ Icc 0 S from ⟨hT,ht⟩)
  have he : exp (κ * T) ≤ exp (κ * R) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hS) κ.coe_nonneg)
  rw [Prod.dist_eq,add_mul,mul_comm (exp _)]
  exact (dist_triangle _ (w T) _).trans (add_le_add
    (h₁.trans (mul_le_mul (le_max_left _ _) he (exp_pos _).le
      (dist_nonneg.trans (le_max_left _ _))))
    (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hv0)))

theorem compare (hF : LipschitzOnWith κ F K) (hv : ∀ x ∈ K, ‖F x‖ ≤ v)
    (hv0 : 0 ≤ v) (hT : T ∈ Icc 0 R) (hS : S ∈ Icc 0 R)
    (hz : FlowPiece F (· ∈ K) T z) (hw : FlowPiece F (· ∈ K) S w) :
    dist (z T) (w S) ≤ (exp (κ * R)+v) * dist (z 0,T) (w 0,S) := by
  rcases le_total T S with h|h
  · exact compare_ordered hF hv hv0 hT.1 h hS.2 hz hw
  rw [dist_comm,dist_comm (z 0,T)]
  exact compare_ordered hF hv hv0 hS.1 h hT.2 hw hz

end ThreeBody.Release.Escape
