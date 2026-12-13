module

public import ThreeBody.InitialLineup
public import ThreeBody.LineWarning

/-! # The alternatives at any energy from arbitrary noncollinear data with zero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E}

def HitsLine (M : Masses) (Z : State E) : Prop :=
  ∃ (T : ℝ) (q v : ℝ → Bodies E), phase q v 0 = Z ∧ Alignment M T q v

def Forever (M : Masses) (Z : State E) : Prop :=
  ∃ q v : ℝ → Bodies E, phase q v 0 = Z ∧ ∀ T : ℝ, 0 < T → Stretch M T q v

lemma HitsLine.bounded (H : HitsLine M Z) : BddAbove (durations M Z) := by
  obtain ⟨_,_,_,rfl,H⟩ := H
  exact H.bounded

lemma Forever.unbounded (H : Forever M Z) : ¬BddAbove (durations M Z) := by
  obtain ⟨q,v,rfl,G⟩ := H
  apply not_bddAbove_iff.mpr
  intro b
  obtain ⟨s,hs⟩ := exists_gt (max b 0)
  have hp := (le_max_right _ _).trans_lt hs
  exact ⟨s,(G (s+1) (by linarith)).duration ⟨hp,by linarith⟩,(le_max_left _ _).trans_lt hs⟩

theorem Forever.nonnegative (H : Forever M Z) (hn : NoSpin M Z.1 Z.2) :
    0 ≤ M.energyOf Z.1 Z.2 := by
  by_contra! he
  exact H.unbounded (negative_bounded hn (neg_pos.mpr he) (neg_neg _).symm)

theorem Forever.unique (G : ∀ T : ℝ, 0 < T → Stretch M T q v)
    (H : ∀ T : ℝ, 0 < T → Stretch M T p w) (he : phase q v 0 = phase p w 0) :
    EqOn (phase q v) (phase p w) (Ici 0) := by
  intro t ht
  have ht' : t < t+1 := lt_add_one _
  have hp := lt_of_le_of_lt (mem_Ici.mp ht) ht'
  exact (G _ hp).same (H _ hp) he ⟨ht,ht'⟩ ht'

variable [CompleteSpace E]

theorem hits_iff (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2) :
    HitsLine M Z ↔ BddAbove (durations M Z) := by
  refine ⟨HitsLine.bounded,fun hb => ?_⟩
  obtain ⟨q,v,h,G⟩ := first_alignment M hq hn hb
  exact ⟨_,q,v,h,G⟩

theorem forever_iff (M : Masses) (hq : triangle Z.1) :
    Forever M Z ↔ ¬BddAbove (durations M Z) := by
  refine ⟨Forever.unbounded,fun hb => ?_⟩
  obtain ⟨z,H⟩ := join_all M hq
  exact ⟨fun u => (z u).1,fun u => (z u).2,H.1,fun _ ht => H.global hb ht⟩

theorem dichotomy (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2) :
    (HitsLine M Z ∧ ¬Forever M Z) ∨ (Forever M Z ∧ ¬HitsLine M Z) := by
  rw [hits_iff hq hn,forever_iff M hq]
  tauto

end ThreeBody.Release
