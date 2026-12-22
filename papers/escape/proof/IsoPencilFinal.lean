import IsoPencilCommon

/-! Continuum many different intersecting prime families of actual ordinary motions at one placement and energy. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma realizes (a : m.m₁=m.m₂) (h t : ℝ) :
    ∃ I p v, (0:ℝ)∈I ∧ (p 0,v 0)=launch m h t ∧ m.CartesianMotion I p v ∧
    cartEquations (arc I p v)=cartEquations (branch m h t) ∧
    positionEquations (arc I p v)=positionEquations (branch m h t) ∧
    (cartEquations (branch m h t)).height=9 ∧ (positionEquations (branch m h t)).height=4 ∧
    Full .x (arc I p v) ∧ ¬algebraicRates (arc I p v) := by
  obtain ⟨⟨I,p,v,i,e,c⟩,f⟩:=IsoStart.decide (valid a h t) (spin a h t)
  have test : IsoStart.test m (launch m h t) := by
    unfold IsoStart.test
    rw [ite_eq_right (leaving m h t)]
    exact ⟨Axial.choose.mpr ⟨_,symmetry a h t⟩,unequal m h t⟩
  obtain ⟨_,b,d,y⟩:=f c i e
  have j:=same_equations c i
  rw [e] at j
  obtain ⟨k,l⟩:=b.mp test
  rw [j.1] at k
  rw [j.2] at l
  exact ⟨I,p,v,i,e,c,j.1,j.2,k,l,(y (leaving m h t) _ (symmetry a h t)).2.2.mpr
    (unequal m h t),(d test).2.1⟩

theorem many (a : m.m₁=m.m₂) (h : ℝ) :
    Function.Injective (branch m h) ∧
    (∃ v,∀ t,(start m h,v)∈branch m h t) ∧
    (∀ t u,t≠u → branch m h t ∩ branch m h u=core m h) ∧
    ∀ t, launch m h t∈branch m h t ∧ branch m h t ⊆ m.shell h 0 ∧
      (cartEquations (branch m h t)).IsPrime ∧ m.algebraicOnEnergy h (branch m h t) ∧
      m.Persists (branch m h t) ∧
      (cartEquations (branch m h t)).height=9 ∧ (positionEquations (branch m h t)).height=4 := by
  obtain ⟨v,g⟩:=meets a h
  refine ⟨injective a h,⟨v,fun t=>included a h t g⟩,fun _ _ n=>intersection a h n,?_⟩
  intro t
  have k:=shell a h t
  obtain ⟨_,_,_,_,_,_,_,_,b,d,_⟩:=realizes a h t
  exact ⟨seed k.1,level k,cart_prime k,closed k,persistent _ _,b,d⟩

end
end Three.IsoPencil
