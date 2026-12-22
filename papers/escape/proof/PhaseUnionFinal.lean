import PhaseUnionClosure

/-! Complete criterion on the union at arbitrary angular momentum, without primeness. -/
namespace Three.PhaseUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def covered (m : Data) (S : Set Snapshot) :=
  ∀ r∈S, ∃ T, describes m r T ∧ T⊆S

theorem sufficient (a : ∀ r∈S,m.Valid r) (w : covered m S) :
    MirrorUnion.lineOrPair S ∧ m.Persists S := by
  constructor
  · intro r i
    obtain ⟨T,c,_⟩:=w r i
    exact closed (a r i) (selected (a r i) c)
  intro I p v c u y i j l
  obtain ⟨T,d,t⟩:=w _ l
  rw [←exact_set (a _ l) d] at t
  exact t (contains_arc c i (holds j))

theorem classify (a : ∀ r∈S,m.Valid r) (b : LineCatalog.algebraicSlices m S) :
    MirrorUnion.lineOrPair S ∧ m.Persists S ↔ covered m S := by
  refine ⟨?_,sufficient a⟩
  rintro ⟨f,u⟩ r i
  obtain ⟨I,p,v,j,y,e,c⟩:=m.local_existence (a r i)
  have h : (p 0,v 0)=r:=Prod.ext y e
  have z : (p 0,v 0)∈S:=by rwa [h]
  have k : MirrorUnion.lineOrPair (arc I p v):=by
    rintro _ ⟨t,l,rfl⟩
    exact f _ (u c j l z)
  have d:=(arc_iff c j).mp k
  rw [h] at d
  obtain ⟨T,q⟩:=choose (a r i) d
  exact ⟨T,q,by rw [←exact_set (a r i) q];exact EqualOrbit.saturate (a r i) b u i⟩

theorem cartesian (a : ∀ r∈S,m.Valid r) (b : LineComplete.polynomial m S) :
    MirrorUnion.lineOrPair S ∧ m.Persists S ↔ covered m S :=
  classify a (LineCatalog.slices b.sliced)

theorem restricted (a : ∀ r∈S,m.Valid r) (b : m.algebraicOnEnergy h S) :
    MirrorUnion.lineOrPair S ∧ m.Persists S ↔ covered m S :=
  classify a (LineCatalog.slices (LineComplete.one_level b))

end
end Three.PhaseUnion
