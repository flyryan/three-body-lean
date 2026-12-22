import CycleMassFinal

/-! Pullback on the twelve relative variables by the inverse cycle. -/
namespace Three.CycleIdeal
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid MvPolynomial CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def back (j : Idx → Idx ⊕ Idx) : Idx → CartesianRing
  | .inl i => -(X (j (.inl i))+X (j (.inr i)))
  | .inr i => X (j (.inl i))

def pull : CartesianRing →+* CartesianRing :=
  eval₂Hom C (Sum.elim (back .inl) (back .inr))

lemma undo (r : Snapshot) :
    (eval (cartVars (state r))).comp pull=eval (cartVars r) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply,pull,eval₂Hom_C,eval_C,eval_C]
  rintro ((i|i)|(i|i)) <;>
    simp only [RingHom.comp_apply,pull,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,
      back,map_neg,map_add,eval_X,cartVars,state,CycleMass.body,Triple.pair,pack,Pi.sub_apply] <;> ring

lemma on_arc (c : m.CartesianMotion I p w) (i : s∈I)
    {f : CartesianRing} (h : f∈cartEquations (Trace.hull m (p s,w s))) :
    pull f∈cartEquations (Trace.hull (data m) (state (p s,w s))) := by
  have j := (Trace.same_equations (CycleMass.motion c) i).1
  change _=cartEquations (Trace.hull (data m) (state (p s,w s))) at j
  rw [←j]
  rintro _ ⟨t,k,rfl⟩
  change ((eval (cartVars (state (p t,w t)))).comp pull) f=0
  rw [undo]
  exact h _ (Trace.contains_arc c i (Trace.holds k))

end
end Three.CycleIdeal
