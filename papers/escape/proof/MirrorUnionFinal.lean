import MirrorUnionOrbit

/-! Complete classification on the union of lineups and equal-sided states at zero angular momentum. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def lineOrPair (S : Set Snapshot) :=
  ∀ r∈S,area r=0 ∨ ∃ t,equalAt t r

lemma at_zero (z : ∀ r∈S,m.angular r.1 r.2=0) : within m S ↔ lineOrPair S := by
  constructor
  · intro f r i
    rcases f _ i with k|k|k
    · exact .inl k
    · exact .inr ⟨.x,k _ _⟩
    exact .inr k.2
  intro f r i
  exact (f _ i).imp_right (fun b=>.inr ⟨z r i,b⟩)

theorem zero (a : ∀ r∈S,m.Valid r) (b : LineCatalog.algebraicSlices m S)
    (z : ∀ r∈S,m.angular r.1 r.2=0) :
    lineOrPair S ∧ m.Persists S ↔ covered m S := by
  rw [←at_zero z,classify a b]

theorem decide (a : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    (test m r ↔ ∃! T,describes m r T) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      (within m (arc I p v) ↔ test m r) ∧
      (m.angular r.1 r.2=0 → (lineOrPair (arc I p v) ↔ test m r)) := by
  obtain ⟨I,p,v,n,k,l,c⟩:=m.local_existence a
  refine ⟨⟨I,p,v,n,Prod.ext k l,c⟩,?_,?_⟩
  · constructor
    · intro q
      obtain ⟨T,d⟩:=find q
      exact ⟨T,d,fun _ e=>(exact_set a e).symm.trans (exact_set a d)⟩
    rintro ⟨T,(⟨e,_⟩|⟨e,_⟩|⟨u,_,_,t,w,_⟩),_⟩
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr ⟨u,Axial.choose.mpr ⟨t,w⟩⟩)
  rintro J q w x g j rfl
  exact ⟨arc_iff g j,fun u=>(at_zero (m:=m) (S:=arc J q w)
    (fun _ z=>(at_level g j z).2.2.trans u)).symm.trans (arc_iff g j)⟩

end
end Three.MirrorUnion
