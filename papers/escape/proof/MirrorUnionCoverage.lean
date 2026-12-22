import MirrorUnionFamilies

/-! Preservation is exactly inclusion of the selected family through each member. -/
namespace Three.MirrorUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def covered (m : Data) (S : Set Snapshot) :=
  ∀ r∈S, ∃ T, describes m r T ∧ T⊆S

theorem sufficient (a : ∀ r∈S,m.Valid r) (w : covered m S) : within m S ∧ m.Persists S := by
  constructor
  · intro r i
    obtain ⟨T,c,_⟩:=w r i
    have b:=included (a r i) c
    rw [←exact_set (a r i) c] at b
    exact b r (seed (a r i))
  intro I p v c u y i j l
  obtain ⟨T,d,t⟩:=w _ l
  rw [←exact_set (a _ l) d] at t
  exact t (contains_arc c i (holds j))

theorem classify (a : ∀ r∈S,m.Valid r) (b : LineCatalog.algebraicSlices m S) :
    within m S ∧ m.Persists S ↔ covered m S := by
  refine ⟨?_,sufficient a⟩
  rintro ⟨f,u⟩ r i
  obtain ⟨I,p,v,j,e,g,c⟩:=m.local_existence (a r i)
  have y : (p 0,v 0)=r:=Prod.ext e g
  have z : (p 0,v 0)∈ S:=by rwa [y]
  have k : within m (arc I p v):=by
    rintro _ ⟨t,l,rfl⟩
    exact f _ (u c j l z)
  have d:=enters c j k
  rw [y] at d
  obtain ⟨T,q⟩:=find d
  exact ⟨T,q,by rw [←exact_set (a r i) q];exact EqualOrbit.saturate (a r i) b u i⟩

theorem cartesian (a : ∀ r∈S,m.Valid r) (b : LineComplete.polynomial m S) :
    within m S ∧ m.Persists S ↔ covered m S :=
  classify a (LineCatalog.slices b.sliced)

theorem restricted (a : ∀ r∈S,m.Valid r) (b : m.algebraicOnEnergy h S) :
    within m S ∧ m.Persists S ↔ covered m S :=
  classify a (LineCatalog.slices (LineComplete.one_level b))

end
end Three.MirrorUnion
