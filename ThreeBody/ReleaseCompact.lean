module

public import ThreeBody.SpinClearance

/-! # A compact set of ordinary states containing every possible continuation -/
@[expose] public section
noncomputable section
open Metric Set Filter Real
open scoped Topology
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t δ : ℝ} {q v : ℝ → Bodies E} {V : Bodies E}

lemma speed_lower (M : Masses) (hv : M.center V = 0) :
    leastMass M * ‖V‖^2 ≤ M.spread V := by
  have hc := M.centered_formula V
  rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hc
  have h₁ := mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)
  have h₂ := mul_nonneg M.h₂.le (sq_nonneg ‖V.2.1‖)
  have h₃ := mul_nonneg M.h₃.le (sq_nonneg ‖V.2.2‖)
  have hw : leastMass M ≤ M.m₂ ∧ leastMass M ≤ M.m₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  rw [Prod.norm_def,Prod.norm_def]
  rcases le_total ‖V.1‖ (max ‖V.2.1‖ ‖V.2.2‖) with h|h
  · rw [max_eq_right h]
    rcases le_total ‖V.2.1‖ ‖V.2.2‖ with w|w
    · rw [max_eq_right w]
      linarith only [hc,h₁,h₂,mul_le_mul_of_nonneg_right hw.2 (sq_nonneg ‖V.2.2‖)]
    rw [max_eq_left w]
    linarith only [hc,h₁,h₃,mul_le_mul_of_nonneg_right hw.1 (sq_nonneg ‖V.2.1‖)]
  rw [max_eq_left h]
  have hw₁ : leastMass M ≤ M.m₁ := min_le_left _ _
  linarith only [hc,h₂,h₃,mul_le_mul_of_nonneg_right hw₁ (sq_nonneg ‖V.1‖)]

def vmax (M : Masses) (δ : ℝ) := √(2*allForces M/(leastMass M*δ))

lemma Drop.velocity_bound (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) (hs : δ ≤ ‖x (q t)‖)
    (ha : d23 (q t) < d12 (q t)) (hb : d12 (q t) < d13 (q t)) :
    ‖v t‖ ≤ vmax M δ := by
  have hp := least_pos M
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    le_div_iff₀ (mul_pos hp hδ)]
  calc
    _ = leastMass M*‖v t‖^2*δ := by ring
    _ ≤ M.spread (v t) * ‖x (q t)‖ :=
      mul_le_mul (speed_lower M (H.stationary ht)) hs hδ.le
        ((mul_nonneg hp.le (sq_nonneg _)).trans (speed_lower M (H.stationary ht)))
    _ ≤ _ := H.speed_limit ht ha.le (ha.trans hb).le

lemma Drop.travel (H : Drop M T q v) {k : ℝ} (hr : r ∈ Icc 0 T)
    (hv : ∀ t ∈ Icc r T, ‖v t‖ ≤ k) : ‖q T-q r‖ ≤ k*(T-r) := by
  have hd (s : ℝ) (hs : s ∈ Icc r T) := H.speed s ⟨hr.1.trans hs.1,hs.2⟩
  exact norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => hv s (Ico_subset_Icc_self hs)) T (right_mem_Icc.mpr hr.2)

def safeSet (E : Type*) [NormedAddCommGroup E] (δ R : ℝ) : Set (State E) :=
  closedBall (0:State E) R ∩ ({z | δ ≤ ‖z.1.2.1-z.1.1‖} ∩
    ({z | δ ≤ ‖z.1.2.2-z.1.2.1‖} ∩ {z | δ ≤ ‖z.1.2.2-z.1.1‖}))

omit [InnerProductSpace ℝ E] in
lemma safe_compact [ProperSpace E] (δ R : ℝ) : IsCompact (safeSet E δ R) := by
  refine (isCompact_closedBall _ _).inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
    exact isClosed_le continuous_const (by fun_prop)

omit [InnerProductSpace ℝ E] in
lemma safe_regular {R : ℝ} (hδ : 0 < δ) {z : State E} (hz : z ∈ safeSet E δ R) :
    Sundman.ordinary z.1 := by
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  exact ⟨hδ.trans_le hz.2.1,hδ.trans_le hz.2.2.1,hδ.trans_le hz.2.2.2⟩

end ThreeBody.Release
