module

public import ThreeBody.DatedCollision
public import ThreeBody.UniformGain

/-! # Ordering the times and energies of all falls to one target -/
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

open Hill Sundman

/-- A positive duration and actual total energy to a target in fixed coordinates.
There is no earlier alignment. The target itself may be singular. -/
def ticket (M : Masses) (Q : Bodies E) (T e : ℝ) :=
  ∃ q v : ℝ → Bodies E, Contact M T q v ∧ q T = Q ∧ -M.binding (q 0) = e

lemma ticket.negative (H : ticket M Q T e) : e < 0 := by
  obtain ⟨q,v,H,hq,rfl⟩ := H
  exact neg_neg_of_pos (binding_pos M (ordinary_triangle M (H.rank 0 (left_mem_Ico.mpr H.time))))

lemma ticket.before (H : ticket M Q T e) (G : ticket M Q S a) : S < T ↔ a < e := by
  obtain ⟨q,v,H,hq,rfl⟩ := H
  obtain ⟨p,w,G,hp,rfl⟩ := G
  exact H.compare_time G (distances_eq.mp (congrArg distances (hq.trans hp.symm)))

lemma ticket.energy (H : ticket M Q T e) (G : ticket M Q S a) : T = S ↔ e = a := by
  obtain ⟨q,v,H,hq,rfl⟩ := H
  obtain ⟨p,w,G,hp,rfl⟩ := G
  rw [neg_inj]
  exact H.clock G (distances_eq.mp (congrArg distances (hq.trans hp.symm)))

theorem pressure_end (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (ho : Hill.positive (distances (q T))) :
    h^2 + h^5*T^2/(12*kappa M^2) ≤ M.binding (q T)^2 := by
  have ht : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := distances_cont.continuousAt.tendsto.comp (end_tendsto H.time H.continuous)
  have hw := (potential_cont M ho).tendsto.comp hl
  apply le_of_tendsto_of_tendsto
    ((((ht.pow 2).const_mul (h^5)).div_const (12*kappa M^2)).const_add (h^2)) (hw.pow 2)
  filter_upwards [Ioo_mem_nhdsLT H.time] with t ht'
  exact Spread.uniform_gain H hh he ht'

lemma ticket.lower (H : ticket M Q T e) (ht : triangle Q) : -M.binding Q < e := by
  obtain ⟨q,v,H,rfl,rfl⟩ := H
  have hp := ordinary_triangle M ht
  have hh := binding_pos M (ordinary_triangle M (H.rank _ (left_mem_Ico.mpr H.time)))
  rw [neg_lt_neg_iff]
  apply lt_of_pow_lt_pow_left₀ 2 (binding_pos M hp).le
  have := kappa_pos M
  have := H.time
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (pressure_end H hh rfl (lengths hp))

theorem schedule {D : Set ℝ} [OrderTopology D]
    (hf : ∀ t : Ioi (0:ℝ), ∃ e : D, ticket M Q t e)
    (hb : ∀ e : D, ∃ t : Ioi (0:ℝ), ticket M Q t e) :
    ∃ F : Ioi (0:ℝ) ≃o D, Continuous F ∧ Continuous F.symm ∧
      ∀ t : Ioi (0:ℝ), ∀ e : ℝ, ticket M Q t e ↔ (F t).val = e := by
  choose f hf using hf
  have hm : StrictMono f := fun _ _ ht => ((hf _).before (hf _)).mp ht
  have hs : Function.Surjective f := by
    intro e
    obtain ⟨t,ht⟩ := hb e
    exact ⟨t,Subtype.ext (((hf t).energy ht).mp rfl)⟩
  let F := StrictMono.orderIsoOfSurjective f hm hs
  refine ⟨F,F.continuous,F.symm.continuous,fun t e => ⟨?_,?_⟩⟩
  · intro he
    exact ((hf t).energy he).mp rfl
  rintro rfl
  exact hf t

end Slice

end ThreeBody.Release
