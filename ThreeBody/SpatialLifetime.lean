module

public import ThreeBody.SpatialTime

/-! # Both endpoints and the all-time theorem for nonzero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma angular_rev (p : Phase) (x y : E) : angular (rev p) x y = -angular p x y := by
  simp only [angular,rev_apply,Prod.fst_neg,Prod.snd_neg,inner_neg_right]
  ring

lemma whole_line {D : Set ℝ} (hc : OrdConnected D) (hu : ¬ BddAbove D) (hl : ¬ BddBelow D) :
    D = univ := by
  apply Set.eq_univ_of_forall
  intro t
  obtain ⟨b,hb,h⟩ := not_bddAbove_iff.mp hu t
  obtain ⟨a,ha,h'⟩ := not_bddBelow_iff.mp hl t
  exact hc.out ha hb ⟨h'.le,h.le⟩

namespace Run
variable (H : Run M e z)
include H

theorem ends_without_spin (hb : BddAbove (lifetime M e z)) (s : ℝ) (x y : E) :
    angular (z s) x y = 0 := by
  have h (t : ℝ) (ht : Clear z t) : angular (z t) x y = 0 := by
    rw [← (H.valid t).angular_eq ht]
    by_contra hh
    have ha : Clear (fun u => z (t+u)) 0 := by simpa only [Clear,add_zero] using ht
    have ho := (H.shift t).cannot_end (x := x) (y := y) ha
    simp only [add_zero] at ho
    exact ho hh (H.translated_upper hb t)
  have hh : Tendsto (fun u => angular (z u) x y) (𝓝[≠] s) (𝓝 (angular (z s) x y)) :=
    ((angular_continuous x y).comp H.full.cont).continuousAt.continuousWithinAt
  exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
    ((H.clear s).mono fun t ht => h t ht)

theorem begins_without_spin (hb : BddBelow (lifetime M e z)) (s : ℝ) (x y : E) :
    angular (z s) x y = 0 := by
  have h := H.past.ends_without_spin ((lower_bound _ _ _).mp hb) (-s) x y
  simpa only [rewind,neg_neg,angular_rev,neg_eq_zero] using h

theorem all_times {x y : E} (h : angular (z s) x y ≠ 0) :
    lifetime M e z = univ :=
  whole_line H.live_interval (fun hb => h (H.ends_without_spin hb s x y))
    (fun hb => h (H.begins_without_spin hb s x y))

theorem finite_past (hb : BddBelow (lifetime M e z)) :
    Tendsto (fun s => pos M (z s)) atBot (𝓝 0) := by
  have h := (H.past.collapse ((lower_bound _ _ _).mp hb)).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def,rewind,neg_neg,pos_rev] using h

theorem right :
    Tendsto (clock M e z) atTop atTop ∨
    ∃ T > 0, Tendsto (clock M e z) atTop (𝓝 T) ∧
      Tendsto (fun s => pos M (z s)) atTop (𝓝 0) ∧
      ∀ s x y, angular (z s) x y = 0 := by
  by_cases hb : BddAbove (lifetime M e z)
  · exact Or.inr ⟨_,H.positive_tip hb,H.terminal hb,H.collapse hb,H.ends_without_spin hb⟩
  left
  apply Filter.tendsto_atTop.mpr
  intro c
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := not_bddAbove_iff.mp hb c
  exact (eventually_ge_atTop s).mono fun _ ht => hs.le.trans (H.increasing.monotone ht)

theorem left :
    Tendsto (clock M e z) atBot atBot ∨
    ∃ T < 0, Tendsto (clock M e z) atBot (𝓝 T) ∧
      Tendsto (fun s => pos M (z s)) atBot (𝓝 0) ∧
      ∀ s x y, angular (z s) x y = 0 := by
  by_cases hb : BddBelow (lifetime M e z)
  · have ha := (lower_bound _ _ _).mp hb
    refine Or.inr ⟨_,neg_neg_of_pos (H.past.positive_tip ha),?_,
      H.finite_past hb,H.begins_without_spin hb⟩
    simpa only [Function.comp_def,clock_rewind,neg_neg] using
      ((H.past.terminal ha).comp tendsto_neg_atBot_atTop).neg
  left
  apply Filter.tendsto_atBot.mpr
  intro c
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := not_bddBelow_iff.mp hb c
  exact (eventually_le_atBot s).mono fun _ ht => (H.increasing.monotone ht).trans hs.le

end Run

end ThreeBody.Space
