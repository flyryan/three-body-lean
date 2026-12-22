import MirrorUnionCoverage

/-! Exact Cartesian and phase identities. Real Cartesian zero-set membership at the launch energy. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem arc_iff (c : m.CartesianMotion I p v) (i : s∈I) :
    within m (arc I p v) ↔ test m (p s,v s) := by
  refine ⟨enters c i,fun a=>?_⟩
  have z:=Trace.valid c _ (holds i)
  obtain ⟨T,d⟩:=find a
  have e:=included z d
  rw [←exact_set z d] at e
  exact fun _ j=>e _ (contains_arc c i j)

theorem ordinary (c : m.CartesianMotion I p v) (i : s∈I) (j : (p s,v s)=r)
    {T : Set Snapshot} (d : describes m r T) :
    let A:=arc I p v
    let h:=m.energy r.1 r.2
    A⊆T ∧ hull m r=T ∧ cartEquations A=cartEquations T ∧
    positionEquations A=positionEquations T ∧ equationsOf A=equationsOf T ∧
    ∀ b,m.Valid b → (b∈T ↔ m.energy b.1 b.2=h ∧ ordinaryZeros A b) := by
  subst r
  have j:=Trace.valid c _ (holds i)
  have k:=at_level c i (holds i)
  dsimp only
  rw [←exact_set j d]
  obtain ⟨x,y⟩:=same_equations c i
  refine ⟨contains_arc c i,rfl,x,y,(exact_ideal c i).trans (Trace.equations j).symm,?_⟩
  intro b v
  rw [ordinaryZeros,x]
  exact cartesian_exact (fun _ a=>a.1) (fun _ a=>(level k a).2.1)
    ((Trace.equations j) ▸ zeros m _) v

end
end Three.MirrorUnion
