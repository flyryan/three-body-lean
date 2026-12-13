module

public import ThreeBody.TravelPiece

/-! # A single solution on the union of all ordinary prefixes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E} {z : ℝ → State E}

def Maximal (M : Masses) (Z : State E) (z : ℝ → State E) :=
  z 0 = Z ∧ ∀ t ∈ durations M Z, Piece M t z

theorem join_all [CompleteSpace E] (M : Masses) (hq : triangle Z.1) :
    ∃ z, Maximal M Z z := by
  obtain ⟨d,hd,w,hw,G⟩ := durations_ne M hq
  have witness (u : ℝ) (hu : u ∈ durations M Z) := hu.2
  choose p hp using witness
  classical
  let z := fun u : ℝ => if h : u ∈ durations M Z then p u h u else w u
  have he (r : ℝ) (hr : r ∈ durations M Z) (u : ℝ) (hu : u ∈ Ioc 0 r) :
      z u = p r hr u := by
    have ha : u ∈ durations M Z := ⟨hu.1,p r hr,(hp r hr).1,(hp r hr).2.prefix hu.2⟩
    rw [show z u = p u ha u from dite_eq_left ha]
    exact piece_same (hp u ha).2 (hp r hr).2 ((hp u ha).1.trans (hp r hr).1.symm)
      (right_mem_Icc.mpr hu.1.le) hu.2
  have hz : z =ᶠ[𝓝 0] w := by
    filter_upwards [gt_mem_nhds hd] with u hu
    by_cases h : u ∈ durations M Z
    · rw [show z u = p u h u from dite_eq_left h]
      exact piece_same (hp u h).2 G ((hp u h).1.trans hw.symm)
        (right_mem_Icc.mpr h.1.le) hu.le
    exact dite_eq_right h
  refine ⟨z,hz.eq_of_nhds.trans hw,?_⟩
  intro u hu t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    obtain ⟨ha,hb⟩ := G 0 (left_mem_Icc.mpr hd.le)
    rw [hz.eq_of_nhds]
    exact ⟨ha,hb.congr_of_eventuallyEq hz⟩
  obtain ⟨s,hs,hs'⟩ := durations_longer hu
  have ht' := ht.2.trans_lt hs'
  have ha : z =ᶠ[𝓝 t] p s hs :=
    eventually_of_mem (Ioo_mem_nhds h ht') fun a ha => he s hs a (Ioo_subset_Ioc_self ha)
  obtain ⟨hb,hc⟩ := (hp s hs).2 t ⟨h.le,ht'.le⟩
  rw [ha.eq_of_nhds]
  exact ⟨hb,hc.congr_of_eventuallyEq ha⟩

lemma Maximal.stretch (H : Maximal M Z z) (hb : BddAbove (durations M Z))
    (hne : (durations M Z).Nonempty) :
    Stretch M (untilLine M Z) (fun s => (z s).1) (fun s => (z s).2) := by
  have ht : 0 < untilLine M Z := hne.choose_spec.1.trans_le (le_csSup hb hne.choose_spec)
  have hh (u : ℝ) (hu : u ∈ Ico 0 (untilLine M Z)) :
      triangle (z u).1 ∧ HasDerivAt z (field M (z u)) u := by
    obtain ⟨s,hs,hu'⟩ := exists_lt_of_lt_csSup hne hu.2
    exact H.2 s hs u ⟨hu.1,hu'.le⟩
  exact ⟨ht,fun _ hu => (hh _ hu).1,fun _ hu => (hh _ hu).2.fst,fun _ hu => (hh _ hu).2.snd⟩

lemma Maximal.global (H : Maximal M Z z) (hb : ¬BddAbove (durations M Z)) (ht : 0 < T) :
    Stretch M T (fun s => (z s).1) (fun s => (z s).2) := by
  obtain ⟨s,hs,h⟩ := not_bddAbove_iff.mp hb T
  exact to_stretch ((H.2 s hs).prefix h.le) ht

end ThreeBody.Release
