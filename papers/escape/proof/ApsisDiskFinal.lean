import ApsisDiskConverse

/-! Uniqueness and completeness of the disk description at all energies, including the boundary. -/
namespace Three.ApsisDisk
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisView ApsisImage
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E E' : Set (V ℝ)}


lemma proper (f : ApsisView.Frame m k H a B S) (d : disk k H E) :
    select k H S E≠S := by
  intro y
  obtain ⟨N,u,h⟩:=PhaseOrbitBase.unit_perp H
  have q : H ⋆₃ ((k+1) • N)=0:=by rw [dot_mul,h,mul_zero]
  have j:=ApsisView.all f q
  have b:=realizes f d
  rw [y] at b
  have r:=(d.2 _ (b.subset j)).2
  rw [mul_dot,dot_mul,u] at r
  nlinarith [f.attractive]

theorem classify (f : ApsisView.Frame m k H a B S) :
    (T⊆S ∧ LineComplete.polynomial m T ∧ m.Persists T) ↔
      T=S ∨ ∃ E, disk k H E ∧ T=select k H S E := by
  constructor
  · rintro ⟨i,p,g⟩
    by_cases n : T=S
    · exact Or.inl n
    exact Or.inr ⟨_,necessary f i p g n,pick f i p.sliced g⟩
  rintro (rfl|⟨E,d,rfl⟩)
  · exact ⟨Set.Subset.rfl,ApsisView.polynomial f,preserved f Set.Subset.rfl (fun _ i _=>i)⟩
  exact ⟨fun _ h=>h.1,converse f d,always f E⟩

theorem unique (f : ApsisView.Frame m k H a B S) (d : disk k H E) (c : disk k H E') :
    select k H S E ⊆ select k H S E' ↔ E ⊆ E' := by
  refine ⟨fun i=>?_,fun j _ h=>⟨h.1,j h.2⟩⟩
  rw [←realizes f d,←realizes f c]
  exact Set.image_mono i

end
end Three.ApsisDisk
