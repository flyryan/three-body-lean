import IsoEqualNecessary

/-! One-state criterion for equilateral motion at arbitrary energy, spin, gravity and positive masses. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


variable {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

theorem exact_hull (v : m.Valid r) : IsoSample.Equal (hull m r) ↔ test r := by
  constructor
  · have i : ∀ q∈hull m r,m.Valid q := fun _ u=>u.1
    exact fun a=>necessary i (invariant_set i (persistent m r)) a (seed v)
  exact fun a _ i=>(sufficient v a i).1

theorem arc_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    (∀ t∈I,∀ e f,RealPhase.dist (p t).pair e=RealPhase.dist (p t).pair f) ↔ test (p s,v s) := by
  constructor
  · intro a
    apply necessary (Trace.valid c) (stable c) _ (holds j)
    rintro _ ⟨t,i,rfl⟩
    exact a t i
  exact fun a _ i=>(sufficient (Trace.valid c _ (holds j)) a (contains_arc c j (holds i))).1

theorem decide (a : m.Valid r) :
    (∃ I p v, (0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      ((∀ t∈I,∀ e f,RealPhase.dist (p t).pair e=RealPhase.dist (p t).pair f) ↔ test r) := by
  obtain ⟨I,p,v,i,d,e,k⟩:=m.local_existence a
  refine ⟨⟨I,p,v,i,Prod.ext d e,k⟩,?_⟩
  rintro J Q W u c j rfl
  exact arc_iff c j

end
end Three.IsoEqual
