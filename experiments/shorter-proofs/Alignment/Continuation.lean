module

public import Alignment.Comparison

/-! # Energy bounds once the order and one nonzero momentum are known -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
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

theorem speed_limit (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    M.kinetic (v t) * ‖rightGap (q t)‖ ≤ 2 * allForces M := by
  have hx : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hb' := binding_upper M (H.rank t ht) ha hb
  rw [← le_div_iff₀ hx,mul_div_assoc]
  exact (H.energy_bound ht).trans (mul_le_mul_of_nonneg_left hb' (by norm_num))

/-- The reduced mass of the pair on the shortest side. -/
def pairWeight (M : Masses) := M.m₂*M.m₃/(M.m₂ + M.m₃)
def clearance (M : Masses) (j : ℝ) := pairWeight M*j^2/(2*allForces M)

lemma weight_pos (M : Masses) : 0 < pairWeight M :=
  div_pos (mul_pos M.h₂ M.h₃) (add_pos M.h₂ M.h₃)

lemma clearance_pos (M : Masses) {j : ℝ} (hj : j ≠ 0) : 0 < clearance M j :=
  div_pos (mul_pos (weight_pos M) (sq_pos_of_ne_zero hj)) (mul_pos (by norm_num) (all_pos M))

lemma pair_lower (M : Masses) (V : Bodies E) : pairWeight M * ‖rightGap V‖^2 ≤ M.kinetic V := by
  have h := sq_nonneg ‖M.m₂ • V.2.1 + M.m₃ • V.2.2‖
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm V.2.2] at h
  rw [pairWeight,div_mul_eq_mul_div,div_le_iff₀ (add_pos M.h₂ M.h₃),rightGap,norm_sub_sq_real,Masses.kinetic]
  linarith only [h,mul_nonneg (mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)) (add_pos M.h₂ M.h₃).le]

omit [InnerProductSpace ℝ E] in
lemma speed_lower (M : Masses) (V : Bodies E) :
    leastMass M * ‖V‖^2 ≤ M.kinetic V := by
  have positive := (least_pos M).le
  have hm : leastMass M ≤ M.m₂ ∧ leastMass M ≤ M.m₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  rw [Prod.norm_def,Prod.norm_def,
    max_pow_of_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)),
    max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _), mul_max_of_nonneg _ _ positive,
    mul_max_of_nonneg _ _ positive, Masses.kinetic,add_assoc]
  have ha := mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)
  have hb := mul_nonneg M.h₂.le (sq_nonneg ‖V.2.1‖)
  have hc := mul_nonneg M.h₃.le (sq_nonneg ‖V.2.2‖)
  apply max_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (add_nonneg hb hc)))
  apply le_trans _ (le_add_of_nonneg_left ha)
  exact max_le ((mul_le_mul_of_nonneg_right hm.1 (sq_nonneg _)).trans (le_add_of_nonneg_right hc))
    ((mul_le_mul_of_nonneg_right hm.2 (sq_nonneg _)).trans (le_add_of_nonneg_left hb))

def vmax (M : Masses) (δ : ℝ) := √(2*allForces M/(leastMass M*δ))

lemma velocity_bound (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) (hs : δ ≤ ‖rightGap (q t)‖)
    (ha : d23 (q t) < d12 (q t)) (hb : d12 (q t) < d13 (q t)) :
    ‖v t‖ ≤ vmax M δ := by
  have hp := least_pos M
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    le_div_iff₀ (mul_pos hp hδ)]
  calc
    _ = leastMass M*‖v t‖^2*δ := by ring
    _ ≤ M.kinetic (v t) * ‖rightGap (q t)‖ :=
      mul_le_mul (speed_lower M (v t)) hs hδ.le
        ((mul_nonneg hp.le (sq_nonneg _)).trans (speed_lower M (v t)))
    _ ≤ _ := speed_limit H ht ha.le (ha.trans hb).le

lemma travel (H : Drop M T q v) {k : ℝ} (hr : r ∈ Icc 0 T)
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
variable {q v : ℝ → Bodies Plane} {σ s : ℝ}

theorem clearance_bound (H : Drop M T q v) (hσ : σ ^ 2 = 1) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    clearance M (P σ (q t) (v t)) ≤ ‖rightGap (q t)‖ := by
  have hp : 0 < ‖rightGap (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hk := speed_limit H ht ha hb
  rw [clearance,div_le_iff₀ (mul_pos (by norm_num) (all_pos M))]
  calc
    _ ≤ pairWeight M*(‖rightGap (q t)‖^2 * ‖rightGap (v t)‖^2) := by
      rw [P,det_sq hσ]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (weight_pos M).le
    _ = ‖rightGap (q t)‖*(pairWeight M * ‖rightGap (v t)‖^2 * ‖rightGap (q t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pair_lower M (v t)) hp.le).trans hk) hp.le

/-! ## Extending the motion inside a compact collision-free set -/

/-- All the inequalities needed to finish a drop hold strictly at one time. -/
def strict (σ : ℝ) (Q V : Bodies Plane) :=
  sorted Q ∧ inward σ Q V ∧ 0 < closing σ Q V

lemma arc (H : Drop M T q v) (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u)) :
    Arc M σ T q v :=
  ⟨fun u hu => Sundman.ordinary_triangle M (H.rank u hu), H.speed, H.newton,
    fun u hu => hS u (Ico_subset_Icc_self hu)⟩

lemma separation (H : Drop M T q v) (hσ : σ^2 = 1) (hm : heavy M)
    (L : Arc M σ T q v) (hs : 0 ≤ s) (hc : strict σ (q s) (v s)) (ht : t ∈ Icc s T) :
    clearance M (P σ (q s) (v s)) ≤ ‖rightGap (q t)‖ ∧
    d23 (q t) < d12 (q t) ∧ d12 (q t) < d13 (q t) := by
  have keep := L.keep hm hs hc.1 (.inr hc.2.1)
  have ho := keep t ht
  have ha := B_pos.mp ho.2
  have hb := A_pos.mp ho.1
  refine ⟨?_,ha,hb⟩
  apply le_trans _ (clearance_bound H hσ ⟨hs.trans ht.1,ht.2⟩ ha.le (ha.trans hb).le)
  rcases ht.1.eq_or_lt with eq|st
  · rw [eq]
  have hj := (L.gain hm hs ht.2 st
    (fun u hu => keep u ⟨hu.1.le,hu.2.le.trans ht.2⟩) (.inr hc.2.1)).2
  unfold clearance
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) (all_pos M)).le
  apply mul_le_mul_of_nonneg_left _ (weight_pos M).le
  simpa only [neg_sq] using pow_le_pow_left₀ hc.2.1.1.le hj.le 2

def cap (M : Masses) (σ : ℝ) (Q V : Bodies Plane) :=
  let k := vmax M (clearance M (P σ Q V))
  max (‖Q‖ + k*(closing σ Q V)⁻¹) k

lemma bound (H : Drop M T q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u)) (hs : s ∈ Icc 0 T)
    (hc : strict σ (q s) (v s)) :
    T ≤ s+(closing σ (q s) (v s))⁻¹ ∧
    (q T,v T) ∈ safeSet Plane (clearance M (P σ (q s) (v s))) (cap M σ (q s) (v s)) := by
  have L := arc H hS
  have hd : T ≤ s+(closing σ (q s) (v s))⁻¹ := by
    rcases hs.2.eq_or_lt with eq|lt
    · exact eq.ge.trans (le_add_of_nonneg_right (inv_pos.mpr hc.2.2).le)
    have keep := L.keep hm hs.1 hc.1 (.inr hc.2.1)
    exact ((L.time hm hs.1 lt (hS T ⟨hs.1.trans hs.2,le_rfl⟩) (.inr hc.2.1)
      (fun u hu => keep u (Ioo_subset_Icc_self hu))).2 hc.2.2).le
  have hδ := clearance_pos M (neg_pos.mp hc.2.1.1).ne
  let k := vmax M (clearance M (P σ (q s) (v s)))
  have hv (u : ℝ) (hu : u ∈ Icc s T) : ‖v u‖ ≤ k := by
    obtain ⟨hl,ha,hb⟩ := separation H hσ hm L hs.1 hc hu
    exact velocity_bound H ⟨hs.1.trans hu.1,hu.2⟩ hδ hl ha hb
  have ht := right_mem_Icc.mpr hs.2
  obtain ⟨hl,ha,hb⟩ := separation H hσ hm L hs.1 hc ht
  refine ⟨hd,?_,hl.trans (le_of_sq_le_sq ha.le (norm_nonneg _)),hl,
      hl.trans (le_of_sq_le_sq (ha.trans hb).le (norm_nonneg _))⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  apply max_le_max _ (hv T ht)
  have hh := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hd) (show 0 ≤ k from sqrt_nonneg _)
  change ‖q T‖ ≤ ‖q s‖ + k * _
  linarith only [hh,travel H hs hv,norm_le_norm_sub_add (q T) (q s)]

def signed (σ : ℝ) (z : State Plane) := S σ z.1

theorem reaches (H : Drop M s q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 s, 0 < S σ (q u)) (hc : strict σ (q s) (v s)) :
    ∃ T z, Reaches (field M) (signed σ) regular s (phase q v) T z := by
  have hp := clearance_pos M (neg_pos.mp hc.2.1.1).ne
  have cont : Continuous (signed σ) := by unfold signed S det leftGap rightGap;fun_prop
  have own : Extension (field M) (signed σ) s (phase q v) s (phase q v) :=
    ⟨le_rfl,fun _ _ => rfl,hS,fun u hu => (H.speed u hu).prodMk (H.newton u hu)⟩
  refine regular_exit H.time.le cont
    (fun _ h => Sundman.ordinary_triangle M (oriented hσ h)) own
    (safe_compact (clearance M (P σ (q s) (v s))) (cap M σ (q s) (v s)))
    (L := s + (closing σ (q s) (v s))⁻¹) ?_
    (fun _ hz => field_regular M (safe_regular hp hz))
    (fun _ hz => regular_near (safe_regular hp hz))
  intro T z G
  have h₀ := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z s = (q s,v s) := G.agrees (right_mem_Icc.mpr H.time.le)
  have hh : Drop M T (fun u => (z u).1) (fun u => (z u).2) :=
    ⟨H.time.trans_le G.length,(congrArg Prod.snd h₀).trans H.rest,
      fun u hu => oriented hσ (G.positive u hu),
      fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd⟩
  have hb := bound hh hσ hm G.positive ⟨H.time.le,G.length⟩ (by rw [h₁];exact hc)
  rw [h₁] at hb
  exact hb

end ThreeBody.Release.Planar
