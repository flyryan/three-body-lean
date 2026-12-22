module

public import SideOrder.Bounds

/-! # Continuation to the first ordinary alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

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
    exact H.velocity_bound ⟨hs.1.trans hu.1,hu.2⟩ hδ hl ha hb
  have ht := right_mem_Icc.mpr hs.2
  obtain ⟨hl,ha,hb⟩ := separation H hσ hm L hs.1 hc ht
  refine ⟨hd,?_,hl.trans (le_of_sq_le_sq ha.le (norm_nonneg _)),hl,
      hl.trans (le_of_sq_le_sq (ha.trans hb).le (norm_nonneg _))⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  apply max_le_max _ (hv T ht)
  have hh := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hd) (show 0 ≤ k from sqrt_nonneg _)
  change ‖q T‖ ≤ ‖q s‖ + k * _
  linarith only [hh,H.travel hs hv,norm_le_norm_sub_add (q T) (q s)]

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
