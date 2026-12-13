module

public import ThreeBody.FlightSchedule

/-! # The exact continuous relation between elapsed time and energy -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

/-- Every prescribed noncollinear target gives a strictly increasing
homeomorphism between positive durations and energies in (-U(Q),0). -/
theorem triangle_schedule [ProperSpace E] (M : Masses) (hq : triangle Q) :
    ∃ F : Ioi (0:ℝ) ≃o Ioo (-M.binding Q) 0, Continuous F ∧ Continuous F.symm ∧
      ∀ t : Ioi (0:ℝ), ∀ e : ℝ, ticket M Q t e ↔ (F t).val = e := by
  apply schedule
  · intro t
    obtain ⟨q,v,H,he,_⟩ := dated_snapshot M hq t.property
    have ht : ticket M Q t.val (-M.binding (q 0)) := ⟨q,v,H.contact,he,rfl⟩
    exact ⟨⟨_,ht.lower hq,ht.negative⟩,ht⟩
  intro e
  have hh := neg_pos.mpr e.property.2
  have hb : -e.val < M.binding Q := by simpa using neg_lt_neg e.property.1
  obtain ⟨T,q,v,H,hb',he⟩ := interior M hh hq hb
  exact ⟨⟨T,H.time⟩,q,v,H.contact,he,by rw [hb',neg_neg]⟩

theorem collision_energy [ProperSpace E] (A : Axes E) (M : Masses)
    (hq : lineup Q) (hn : ¬ Hill.positive (distances Q)) (he : e < 0) :
    ∃ T : Ioi (0:ℝ), ticket M Q T e := by
  have hh := neg_pos.mpr he
  have hw := ray_collision A M (line_mem hq) hn hh
  obtain ⟨X,hX⟩ := hw
  obtain ⟨S,q,v,H,hb,_,hf⟩ := firstMap_spec X
  let T := S/factor (-e)
  have ht : 0 < T := div_pos H.time (factor_pos hh)
  have hs : factor (-e) * T = S := mul_div_cancel₀ _ (factor_pos hh).ne'
  rw [← hs] at H hf
  have G := scaled_first hh ht H
  have hl := scaled_finish hh (hf.trans hX)
  obtain ⟨R,a,ha⟩ := (distances_eq.mp hl).placement
  exact ⟨⟨T,ht⟩,_,_,(G.place R a).toContact,ha,
    by rw [(place_distances R a _).binding M,scaled_source hh hb,neg_neg]⟩

/-- For a collision the lower endpoint of the energy interval disappears. -/
theorem collision_schedule [ProperSpace E] (A : Axes E) (M : Masses)
    (hq : lineup Q) (hn : ¬ Hill.positive (distances Q)) :
    ∃ F : Ioi (0:ℝ) ≃o Iio (0:ℝ), Continuous F ∧ Continuous F.symm ∧
      ∀ t : Ioi (0:ℝ), ∀ e : ℝ, ticket M Q t e ↔ (F t).val = e := by
  apply schedule
  · intro t
    obtain ⟨q,v,H,he,_⟩ := dated_collision A M hq hn t.property
    have ht : ticket M Q t.val (-M.binding (q 0)) := ⟨q,v,H.toContact,he,rfl⟩
    exact ⟨⟨_,ht.negative⟩,ht⟩
  exact fun e => collision_energy A M hq hn e.property

end Slice

end ThreeBody.Release
