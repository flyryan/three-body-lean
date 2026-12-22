import PhaseSectorFinal

/-! List of the explicit families passing the union test at arbitrary angular momentum. -/
namespace Three.PhaseUnion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoCartesian
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def test (m : Data) (r : Snapshot) :=
  LineComplete.permitted m r ∨ IsoEqual.test r ∨ PhaseStart.matched m r

def describes (m : Data) (r : Snapshot) (T : Set Snapshot) :=
  MirrorUnion.describes m r T ∨
    ∃ t, PhaseSector.turns m t r ∧ T=PhaseSector.family m t r

lemma choose (a : m.Valid r) (k : test m r) : ∃ T,describes m r T := by
  by_cases n : LineComplete.permitted m r
  · exact ⟨_,.inl (.inl ⟨n,rfl⟩)⟩
  by_cases q : IsoEqual.test r
  · exact ⟨_,.inl (.inr (.inl ⟨q,rfl⟩))⟩
  obtain ⟨t,u,v⟩:=((Or.resolve_left k n).resolve_left q)
  by_cases z : m.angular r.1 r.2=0
  · have s : r∈m.shell (m.energy r.1 r.2) 0:=⟨a,rfl,z⟩
    have d:=IsoJets.matching a u v
    have h:=(IsoJets.through_state s).mp (Axial.choose.mpr ⟨t,d⟩)
    obtain ⟨T,i⟩:=MirrorUnion.find (m:=m) (r:=r) (.inr (.inr ⟨z,h⟩))
    exact ⟨T,.inl i⟩
  exact ⟨_,.inr ⟨t,⟨z,fun b=>n (.inl b),q,u,v⟩,rfl⟩⟩

lemma exact_set {T : Set Snapshot} (a : m.Valid r) (e : describes m r T) : hull m r=T := by
  rcases e with i | ⟨t,j,rfl⟩
  · exact MirrorUnion.exact_set a i
  exact PhaseSector.identified a j

lemma selected {T : Set Snapshot} (a : m.Valid r) (e : describes m r T) : test m r := by
  rcases e with (⟨w,_⟩|⟨z,_⟩|⟨l,_,_,t,d,_⟩) | ⟨t,g,_⟩
  · exact .inl w
  · exact .inr (.inl z)
  · have h : r∈m.shell (m.energy r.1 r.2) 0:=⟨a,rfl,l⟩
    have o:=d.orthogonal (Set.singleton_subset_iff.mpr h) (Set.mem_singleton _)
    exact .inr (.inr ⟨t,d.mass,o⟩)
  exact .inr (.inr ⟨t,g.2.2.2⟩)

end
end Three.PhaseUnion
