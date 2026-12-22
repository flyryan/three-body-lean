import IsoCartesianChoose

/-! The fixed-base test involves three scalar equalities per edge family, or four vanishing dot products. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


variable {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

def test (m : Data) (t : Edge) (r : Snapshot) :=
  IsoEqual.test r ∨ (twin m t=Jacobi.opposite m (Axial.right t) ∧ IsoJets.orthogonal t r)

theorem hull_iff (z : m.Valid r) :
    pairs t (hull m r) ↔ test m t r := by
  have v : ∀ u∈hull m r,m.Valid u:=fun _ i=>i.1
  constructor
  · intro a
    have q : (equationsOf (hull m r)).IsPrime:=by rw [equations z];exact prime _ _
    rcases necessary v q (invariant_set v (persistent m r)) a with l|⟨d,e⟩
    · exact .inl ((IsoEqual.exact_hull z).mp l)
    exact .inr ⟨d,e _ (seed z)⟩
  rintro (b|⟨k,d⟩)
  · exact fun q i=>(IsoEqual.exact_hull z).mpr b q i _ _
  exact (IsoJets.matching z k d).dist

set_option maxHeartbeats 600000 in
theorem fixed_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    pairs t (arc I p v) ↔ test m t (p s,v s) := by
  have z:=Trace.valid c _ (holds j)
  have i : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c j];exact prime _ _
  constructor
  · intro d
    rcases necessary (Trace.valid c) i (stable c) d with y|⟨a,k⟩
    · exact .inl ((IsoEqual.arc_iff c j).mp fun u e=>y (p u,v u) (holds e))
    exact .inr ⟨a,k (p s,v s) (holds j)⟩
  exact fun b _ a=>(hull_iff z).mpr b _ (contains_arc c j a)

theorem arc_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    detected (arc I p v) ↔ ∃ t,test m t (p s,v s) := by
  have i : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c j];exact prime _ _
  constructor
  · intro d
    obtain ⟨t,e⟩:=choose (Trace.valid c) i d
    exact ⟨t,(fixed_iff c j).mp e⟩
  rintro ⟨t,b⟩ q k
  exact ⟨t,(fixed_iff c j).mpr b q k⟩

end
end Three.IsoCartesian
