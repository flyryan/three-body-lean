module

public import SideOrder.Duration

/-! # Energy bounds once the order and one nonzero momentum are known -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t δ : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Metric

def allForces (M : Masses) := M.G*M.m₁*M.m₂+M.G*M.m₂*M.m₃+M.G*M.m₁*M.m₃
def leastMass (M : Masses) := min M.m₁ (min M.m₂ M.m₃)

lemma all_pos (M : Masses) : 0 < allForces M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold allForces
  positivity

lemma least_pos (M : Masses) : 0 < leastMass M :=
  lt_min M.h₁ (lt_min M.h₂ M.h₃)

lemma binding_upper (M : Masses) (hq : triangle Q) (ha : d23 Q ≤ d12 Q)
    (hb : d23 Q ≤ d13 Q) : M.binding Q ≤ allForces M / ‖rightGap Q‖ := by
  obtain ⟨_,hp,_⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have hx : ‖rightGap Q‖ ≤ ‖Q.2.1-Q.1‖ := le_of_sq_le_sq ha (norm_nonneg _)
  have hy : ‖rightGap Q‖ ≤ ‖Q.2.2-Q.1‖ := le_of_sq_le_sq hb (norm_nonneg _)
  rw [Masses.binding,allForces,add_div,add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hx) le_rfl)
    (div_le_div_of_nonneg_left (by positivity) hp hy)

theorem Drop.speed_limit (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    M.spread (v t) * ‖rightGap (q t)‖ ≤ 2 * allForces M := by
  have h := H.energy ht
  have hp := Sundman.binding_pos M (Sundman.ordinary_triangle M (H.rank 0 (left_mem_Icc.mpr H.time.le)))
  have hx : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hb' := binding_upper M (H.rank t ht) ha hb
  rw [Masses.energyOf] at h
  rw [← le_div_iff₀ hx,mul_div_assoc]
  linarith only [h,hp,hb']

def pairWeight (M : Masses) := M.m₂*M.m₃/M.total
def clearance (M : Masses) (j : ℝ) := pairWeight M*j^2/(2*allForces M)

lemma weight_pos (M : Masses) : 0 < pairWeight M :=
  div_pos (mul_pos M.h₂ M.h₃) M.total_pos

lemma clearance_pos (M : Masses) {j : ℝ} (hj : j ≠ 0) : 0 < clearance M j :=
  div_pos (mul_pos (weight_pos M) (sq_pos_of_ne_zero hj)) (mul_pos (by norm_num) (all_pos M))

lemma pair_lower (M : Masses) (V : Bodies E) : pairWeight M * ‖rightGap V‖^2 ≤ M.spread V := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  simp only [pairWeight,rightGap,rightGap,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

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
    (hδ : 0 < δ) (hs : δ ≤ ‖rightGap (q t)‖)
    (ha : d23 (q t) < d12 (q t)) (hb : d12 (q t) < d13 (q t)) :
    ‖v t‖ ≤ vmax M δ := by
  have hp := least_pos M
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    le_div_iff₀ (mul_pos hp hδ)]
  calc
    _ = leastMass M*‖v t‖^2*δ := by ring
    _ ≤ M.spread (v t) * ‖rightGap (q t)‖ :=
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

variable {z : ℝ → State E}

open Scalene (Plane)
namespace Planar
variable {q v : ℝ → Bodies Plane} {σ : ℝ}

theorem clearance_bound (H : Drop M T q v) (hσ : σ ^ 2 = 1) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    clearance M (P σ (q t) (v t)) ≤ ‖rightGap (q t)‖ := by
  have hp : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hk := H.speed_limit ht ha hb
  rw [clearance,div_le_iff₀ (mul_pos (by norm_num) (all_pos M))]
  calc
    _ ≤ pairWeight M*(‖rightGap (q t)‖^2 * ‖rightGap (v t)‖^2) := by
      rw [P,det_sq hσ]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (weight_pos M).le
    _ = ‖rightGap (q t)‖*(pairWeight M * ‖rightGap (v t)‖^2 * ‖rightGap (q t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pair_lower M (v t)) hp.le).trans hk) hp.le

end Planar
end ThreeBody.Release
