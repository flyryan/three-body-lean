module

public import ThreeBody.DelaySufficient

/-! # The complete time and energy intervals at any specified arrangement -/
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

open Hill Slice

/-- The graph of admissible (time, energy) pairs, with both projections
one-to-one. The intervals need not include either endpoint. -/
def Schedule (M : Masses) (Q : Bodies E) (D I : Set ℝ) : Prop :=
  ∃ F : D ≃o I, Continuous F ∧ Continuous F.symm ∧
    ∀ T e : ℝ, ticket M Q T e ↔ ∃ t : D, t.val = T ∧ (F t).val = e

omit [ProperSpace E] in
lemma complete_graph {D I : Set ℝ}
    (hi : ∀ t e : ℝ, ticket M Q t e → t ∈ D)
    (hf : ∃ F : D ≃o I, Continuous F ∧ Continuous F.symm ∧
      ∀ t : D, ∀ e : ℝ, ticket M Q t e ↔ (F t).val = e) : Schedule M Q D I := by
  obtain ⟨F,hc,hd,hs⟩ := hf
  refine ⟨F,hc,hd,fun T e => ⟨?_,?_⟩⟩
  · exact fun h => ⟨⟨T,hi T e h⟩,rfl,(hs _ e).mp h⟩
  rintro ⟨t,rfl,he⟩
  exact (hs _ _).mpr he

theorem ordinary_schedule (A : Axes E) (M : Masses) (hq : lineup Q)
    (hp : Hill.positive (distances Q)) :
    Schedule M Q (Ioi (delay A M (distances Q))) (Ioo (-(gauge A M (distances Q))⁻¹) 0) := by
  let D := Ioi (delay A M (distances Q))
  let I := Ioo (-(gauge A M (distances Q))⁻¹) 0
  have hf (t : D) : ∃ e : I, ticket M Q t e := by
    obtain ⟨h,hh,hg⟩ := later_ticket A M hq hp t.property
    exact ⟨⟨-h,neg_lt_neg hh.2,neg_neg_of_pos hh.1⟩,hg⟩
  have hb (e : I) : ∃ t : D, ticket M Q t e := by
    have hh := neg_pos.mpr e.property.2
    have he : -e.val < (gauge A M (distances Q))⁻¹ := by
      simpa using neg_lt_neg e.property.1
    have hw := ((gauge_defined A M hp (line_mem hq).1).inside _ hh.le).mpr he
    have hg := clock_ticket A M hh (Q := Q) ((normalize_record A M hh _).1.mpr hw)
    rw [neg_neg] at hg
    exact ⟨⟨_,above_delay A hq hg⟩,hg⟩
  choose f hf using hf
  have hm : StrictMono f := fun _ _ ht => ((hf _).before (hf _)).mp ht
  have hu : Function.Surjective f := by
    intro e
    obtain ⟨t,ht⟩ := hb e
    exact ⟨t,Subtype.ext (((hf t).energy ht).mp rfl)⟩
  let F := StrictMono.orderIsoOfSurjective f hm hu
  refine complete_graph (fun _ _ h => above_delay A hq h)
    ⟨F,F.continuous,F.symm.continuous,fun t e => ⟨?_,?_⟩⟩
  · intro he
    exact ((hf t).energy he).mp rfl
  rintro rfl
  exact hf t

def times (A : Axes E) (M : Masses) (Q : Bodies E) : Set ℝ := by
  classical
  exact if lineup Q then Ioi (delay A M (distances Q)) else Ioi 0

def energies (A : Axes E) (M : Masses) (Q : Bodies E) : Set ℝ := by
  classical
  exact if lineup Q then
    if Hill.positive (distances Q) then Ioo (-(gauge A M (distances Q))⁻¹) 0 else Iio 0
  else Ioo (-M.binding Q) 0

/-- A single statement for all photographs taken after release, up to
and including the first lineup. Release itself is excluded. -/
theorem all_schedules (A : Axes E) (M : Masses) (Q : Bodies E) :
    Schedule M Q (times A M Q) (energies A M Q) := by
  have ht : ∀ t e, ticket M Q t e → t ∈ Ioi (0:ℝ) := by
    rintro _ _ ⟨q,v,H,_,_⟩
    exact H.time
  by_cases hq : lineup Q
  · rw [times,energies,ite_eq_left hq,ite_eq_left hq]
    by_cases hp : Hill.positive (distances Q)
    · rw [ite_eq_left hp]
      exact ordinary_schedule A M hq hp
    rw [ite_eq_right hp,delay_zero A M hp]
    exact complete_graph ht (collision_schedule A M hq hp)
  rw [times,energies,ite_eq_right hq,ite_eq_right hq]
  exact complete_graph ht (triangle_schedule M (not_not.mp (mt (line_iff _).mpr hq)))

end Edge

end ThreeBody.Release
