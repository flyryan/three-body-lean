import PhaseUnionArc

/-! A single family gives all phase and Cartesian zero tests on the launch energy. -/
namespace Three.PhaseUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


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

theorem decide (a : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    (test m r ↔ ∃! T,describes m r T) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      (MirrorUnion.lineOrPair (arc I p v) ↔ test m r) := by
  refine ⟨(PhaseStart.decide a).1,unique a,?_⟩
  rintro _ _ _ _ c i rfl
  exact arc_iff c i

lemma closed (a : m.Valid r) (w : test m r) : area r=0 ∨ ∃ t,IsoCartesian.equalAt t r := by
  obtain ⟨⟨I,p,v,j,e,c⟩,_,f⟩:=decide a
  have h:=(f c j e).mpr w _ (holds j)
  rwa [e] at h

end
end Three.PhaseUnion
