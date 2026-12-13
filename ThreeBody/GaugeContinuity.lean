module

public import ThreeBody.LineGauge

/-! # The reciprocal threshold extends continuously through both kinds of collision -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill

lemma inside_near (hs : s ∈ lineSet) (hr : 0 ≤ r) (hi : r • s ∈ possible E M h) :
    ∀ᶠ u in 𝓝[lineSet] s, r • u ∈ possible E M h := by
  let f (s : lineSet) : lineSet := ⟨r • s.val,line_scaled s.property hr⟩
  have hf : Continuous f := (show Continuous (fun s : lineSet => r • s.val) from by fun_prop).subtype_mk _
  obtain ⟨X,hX⟩ := hi
  have hg : f ⟨s,hs⟩ ∈ range (lineMap (E := E) (M := M) (h := h)) :=
    ⟨X,Subtype.ext hX⟩
  have hw := (hf.tendsto ⟨s,hs⟩).eventually ((open_embedding M h).isOpen_range.mem_nhds hg)
  rw [nhdsWithin_eq_map_subtype_coe hs]
  apply eventually_map.mpr
  filter_upwards [hw] with u hu
  obtain ⟨Y,hY⟩ := hu
  exact ⟨Y,congrArg Subtype.val hY⟩

lemma below_test (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (ha : 0 < a) :
    (a⁻¹ • s ∈ possible E M 1 ↔ gauge A M s < a) ∧
    (a⁻¹ • s ∈ closure (possible E M 1) ↔ gauge A M s ≤ a) := by
  have hw := gauge_test A M hs (inv_pos.mpr ha).le
  rwa [inv_mul_lt_iff₀ ha,inv_mul_le_iff₀ ha,mul_one] at hw

theorem gauge_cont (A : Axes E) (M : Masses) : ContinuousOn (gauge A M) lineSet := by
  intro s hs
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    rcases lt_or_ge a 0 with hb|hb
    · exact Eventually.of_forall fun u => hb.trans_le (gauge_nonneg A M u)
    obtain ⟨b,hb₁,hb₂⟩ := exists_between ha
    have hp := hb.trans_lt hb₁
    have ho : b⁻¹ • s ∈ (closure (possible E M 1))ᶜ :=
      fun h => hb₂.not_ge ((below_test A M hs hp).2.mp h)
    have hc : Continuous (fun s : Triple => b⁻¹ • s) := by fun_prop
    have hh := (hc.tendsto s).eventually (isClosed_closure.isOpen_compl.mem_nhds ho)
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with u hu he
    exact hb₁.trans (lt_of_not_ge fun h => he ((below_test A M hu hp).2.mpr h))
  intro b hb
  have hp := (gauge_nonneg A M s).trans_lt hb
  have hi := (below_test A M hs hp).1.mpr hb
  filter_upwards [self_mem_nhdsWithin,inside_near hs (inv_pos.mpr hp).le hi] with u hu he
  exact (below_test A M hu hp).1.mp he

theorem cutoff_cont (A : Axes E) (M : Masses) :
    ContinuousOn (fun s => (gauge A M s)⁻¹) {s | Hill.positive s ∧ OnLine s} := by
  refine ContinuousOn.inv₀ ((gauge_cont A M).mono ?_) ?_
  · exact fun _ h => ⟨h.2,h.1.1.le,h.1.2.1.le,h.1.2.2.le⟩
  exact fun _ h => (gauge_positive A M h.1 h.2).ne'

theorem cutoff_diverges (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (hn : ¬ Hill.positive s) :
    Tendsto (fun s => (gauge A M s)⁻¹) (𝓝[{s | Hill.positive s ∧ OnLine s}] s) atTop := by
  have hi : {s | Hill.positive s ∧ OnLine s} ⊆ lineSet :=
    fun _ h => ⟨h.2,h.1.1.le,h.1.2.1.le,h.1.2.2.le⟩
  have hc := ((gauge_cont A M s hs).mono hi).tendsto
  rw [gauge_zero A M hn] at hc
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu using gauge_positive A M hu.1 hu.2

end Edge

end ThreeBody.Release
