module

public import ThreeBody.SpatialTurnCounts

/-! # Recovering all earlier turns from one longer certified list -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {e : ℝ} {T : ℚ}
  {ns ms : List Report} {τ : Fin ms.length → ℝ}

/-- Every selected time interval ends before the new cutoff and all
remaining intervals start after it. -/
def Initial (ns ms : List Report) (T : ℚ) (h : ns.length ≤ ms.length) :=
  (∀ i, ns.get i = ms.get (Fin.castLE h i) ∧ (ns.get i).right ≤ T) ∧
  ∀ j, ns.length ≤ j.val → T ≤ (ms.get j).left

instance (ns ms : List Report) (T : ℚ) (h : ns.length ≤ ms.length) :
    Decidable (Initial ns ms T h) := by unfold Initial; infer_instance

theorem before (he : Enumeration F 0 e ms τ) (hc : (T:ℝ) ≤ e)
    {h : ns.length ≤ ms.length} (hi : Initial ns ms T h) :
    Enumeration F 0 T ns (fun i => τ (Fin.castLE h i)) := by
  have hb : ∀ i, (ns.get i).Contains F (τ (Fin.castLE h i)) := by
    intro i
    rw [(hi.1 i).1]
    exact he.bounds _
  refine ⟨fun _ _ hij => he.strict hij,hb,?_⟩
  intro p t
  constructor
  · rintro ⟨⟨ht,ht'⟩,hv⟩
    obtain ⟨j,rfl,rfl⟩ := (he.exact_iff p t).mp ⟨⟨ht,ht'.trans_le hc⟩,hv⟩
    have hj : j.val < ns.length := by
      by_contra! hh
      exact ht'.not_ge (((Rat.cast_le (K := ℝ)).mpr (hi.2 j hh)).trans
        (he.bounds j).1.1.le)
    exact ⟨⟨j.val,hj⟩,congrArg Report.label (hi.1 ⟨j.val,hj⟩).1,rfl⟩
  rintro ⟨i,rfl,rfl⟩
  obtain ⟨ht,hv⟩ := (he.exact_iff _ _).mpr ⟨Fin.castLE h i,congrArg Report.label (hi.1 i).1.symm,rfl⟩
  exact ⟨⟨ht.1,(hb i).1.2.trans_le ((Rat.cast_le (K := ℝ)).mpr (hi.1 i).2)⟩,hv⟩

end Newton.Extended

end ThreeBody.Space
