import EqualOrbitCover

/-! All equilateral orbits, from the initial data to the exact real equation family. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem orbit {v₀ : ℝ → Triple} (v : m.Valid r) (a : IsoEqual.test r) (c : m.CartesianMotion I p v₀)
    (i : s∈I) (j : (p s,v₀ s)=r) :
    let S:={b | Target m r b}
    hull m r=S ∧ arc I p v₀ ⊆ S ∧
      cartEquations (arc I p v₀)=cartEquations S ∧ equationsOf (arc I p v₀)=equationsOf S := by
  subst r
  have e : hull m (p s,v₀ s)={b | Target m (p s,v₀ s) b}:=Set.ext fun _=>full v a
  dsimp only
  rw [←e,exact_ideal c i,equations v]
  exact ⟨rfl,contains_arc c i,(same_equations c i).1,rfl⟩

set_option maxHeartbeats 650000 in
theorem decide (u : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      let S:={b | Target m r b}
      (IsoSample.Equal (arc I p v) ↔ IsoEqual.test r) ∧
      (IsoEqual.test r → hull m r=S ∧ arc I p v ⊆ S ∧
        cartEquations (arc I p v)=cartEquations S ∧ equationsOf (arc I p v)=equationsOf S) := by
  obtain ⟨k,d⟩:=IsoEqual.decide u
  refine ⟨k,?_⟩
  intro I p v s c i j
  refine ⟨?_,fun e=>orbit u e c i j⟩
  rw [←d c i j]
  constructor
  · exact fun g z a=>g (p z,v z) (holds a)
  rintro f _ ⟨t,k,rfl⟩
  exact f t k

end
end Three.EqualOrbit
