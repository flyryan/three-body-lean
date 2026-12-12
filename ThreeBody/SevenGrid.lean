module

public import ThreeBody.SevenRefine

/-! # Which cells can pass a test on the endpoint signs? -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven.Plan

abbrev Index := Fin 864

def lo (j : Index) : ℝ := j.val / 12
def hi (j : Index) : ℝ := (j.val+1) / 12

lemma limits (j : Index) : 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 72 ∧ hi j - lo j ≤ 1 := by
  have h : (j.val : ℝ) ≤ 863 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold lo hi
  exact ⟨by positivity,by linarith only,by linarith only [h],by linarith only⟩

lemma ordered {i j : Index} (h : i < j) : hi i ≤ lo j := by
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold hi lo
  linarith only [hh]

lemma within {s : ℝ} {j : Index} (hs : s ∈ Ioo (lo j) (hi j)) : s ∈ Ioo (0:ℝ) 72 :=
  ⟨(limits j).1.trans_lt hs.1,hs.2.trans_le (limits j).2.2.1⟩

lemma disjoint {i j : Index} {s : ℝ} (hi' : s ∈ Ioo (lo i) (hi i))
    (hj' : s ∈ Ioo (lo j) (hi j)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hi'.2.trans_le (ordered h)).not_ge hj'.1.le)
  · exact h
  exact False.elim ((hj'.2.trans_le (ordered h)).not_ge hi'.1.le)

/-- True endpoint signs suffice to force an interior local minimum,
without any assumption about the number of critical points. -/
theorem interior_minimum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hl : deriv f a < 0) (hr : 0 < deriv f b) :
    ∃ s ∈ Ioo a b, IsLocalMin f s ∧ f s ≤ f a := by
  obtain ⟨s,hs,hf⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have ha : a < s := by
    apply hs.1.lt_of_ne
    rintro rfl
    have hd := differentiableAt_of_deriv_ne_zero hl.ne
    refine hl.not_ge (ge_of_tendsto
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2 ?_)
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hf (Ioo_subset_Icc_self ht))) (sub_nonneg.mpr ht.1.le)
  have hb : s < b := by
    apply hs.2.lt_of_ne
    intro h
    subst s
    have hd := differentiableAt_of_deriv_ne_zero hr.ne'
    refine hr.not_ge (le_of_tendsto
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1 ?_)
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf (Ioo_subset_Icc_self ht)))
      (sub_nonpos.mpr ht.2.le)
  exact ⟨s,⟨ha,hb⟩,hf.isLocalMin (Icc_mem_nhds ha hb),hf (left_mem_Icc.mpr hab.le)⟩

/-- What the endpoint acceptance test must imply in exact arithmetic. -/
structure Crossing (D : Distances) (τ : ℝ → ℝ) (p : Pair) (j : Index) : Prop where
  pair : allowed p
  start : 0 < τ (lo j)
  finish : τ (hi j) < 12
  small : D p (τ (lo j)) < 3/5
  cont : ContinuousOn (D p ∘ τ) (Icc (lo j) (hi j))
  left : deriv (D p ∘ τ) (lo j) < 0
  right : 0 < deriv (D p ∘ τ) (hi j)

variable {D : Distances} {τ : ℝ → ℝ} {p : Pair} {j : Index}

theorem Crossing.event (C : Clock τ 72) (H : Crossing D τ p j) :
    ∃ s ∈ Ioo (lo j) (hi j), (p,τ s) ∈ Events D := by
  obtain ⟨s,hs,hm,hl⟩ := interior_minimum (limits j).2.1 H.cont H.left H.right
  have su := within hs
  have hh := Ioo_subset_Icc_self su
  exact ⟨s,hs,H.pair,⟨H.start.trans (C.strict ⟨(limits j).1,hs.1.le.trans su.2.le⟩ hh hs.1), (C.strict hh ⟨su.1.le.trans hs.2.le,(limits j).2.2.1⟩ hs.2).trans H.finish⟩,
    hl.trans_lt H.small,(C.local_min su).mp hm⟩

end Seven.Plan

end ThreeBody
