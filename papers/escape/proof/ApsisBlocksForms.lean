import ApsisBlocksLocus

/-! Define the possible pieces and verify that finite unions have all the stated properties. -/
namespace Three.ApsisBlocks
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial ApsisEnergy
variable {m : Data} {h t : ℝ} {ℓ B : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {G : Set (Set Snapshot)}


def allowed (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) :=
  ∃ t, central m t ∧ (S=ApsisEnergy.locus m t h ℓ ∨ ∃ B, S=part m t h ℓ B)

def built (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) :=
  ∃ G : Set (Set Snapshot), G.Finite ∧ (∀ T∈G, allowed m h ℓ T) ∧ S=⋃₀ G

lemma properties (a : allowed m h ℓ T) :
    T ⊆ m.shell h ℓ ∧ Straight T ∧ m.Persists T ∧ determined m T := by
  obtain ⟨t,_,d⟩ := a
  have v : T ⊆ ApsisEnergy.locus m t h ℓ := by
    rcases d with rfl|⟨B,rfl⟩
    · exact Set.Subset.rfl
    exact fun _ i => i.1
  refine ⟨fun _ i => (v i).1,?_,?_,?_⟩
  · intro b j
    change x b.1.pair ×₃ y b.1.pair=0
    rw [(v j).2.pos,cross_scaled,cross_self,smul_zero]
  · intro I p w c s u i j k
    have z := (ApsisEnergy.same (v k)).mp (contains_arc c i (holds j))
    rcases d with rfl|⟨B,rfl⟩
    · exact z.1
    exact ⟨z.1,z.2.trans k.2⟩
  rcases d with rfl|⟨B,rfl⟩
  · exact whole
  exact point

theorem assemble (d : built m h ℓ S) :
    S ⊆ m.shell h ℓ ∧ m.algebraicOnEnergy h S ∧ Straight S ∧ m.Persists S := by
  obtain ⟨G,k,u,rfl⟩ := d
  have v : ⋃₀ G ⊆ m.shell h ℓ := by
    rintro _ ⟨T,i,j⟩
    exact (properties (u T i)).1 j
  refine ⟨v,algebraic v (finite k fun T i => (properties (u T i)).2.2.2),?_,?_⟩
  · rintro b ⟨T,i,j⟩
    exact (properties (u T i)).2.1 _ j
  rintro I p w c s b i j ⟨T,y,g⟩
  exact ⟨T,y,(properties (u T y)).2.2.1 c i j g⟩

end
end Three.ApsisBlocks
