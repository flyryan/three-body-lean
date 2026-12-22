import ApsisFamilyFinal

/-! Closure by phase identities and finite unions on a fixed shell. -/
namespace Three.ApsisBlocks
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial ApsisEnergy
variable {m : Data} {h t : ℝ} {ℓ B : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {G : Set (Set Snapshot)}


def determined (m : Data) (S : Set Snapshot) :=
  ∀ b, m.Valid b → equationsOf S ≤ RingHom.ker (observe (relative b)) → b∈S

lemma algebraic (s : S ⊆ m.shell h ℓ) (d : determined m S) :
    m.algebraicOnEnergy h S := by
  have v : ∀ b∈S, m.Valid b := fun _ i => (s i).1
  apply exact_on_energy v (fun _ i => (s i).2.1)
  apply Frame.exact_locus v
  intro b j
  exact ⟨d b j,fun i _ z => z _ (Set.mem_image_of_mem _ i)⟩

lemma union (a : determined m S) (c : determined m T) :
    determined m (S ∪ T) := by
  intro b j k
  by_cases d : equationsOf S ≤ RingHom.ker (observe (relative b))
  · exact Or.inl (a b j d)
  obtain ⟨f,i,y⟩ := Set.not_subset.mp (show ¬(equationsOf S : Set Phase) ⊆
    (RingHom.ker (observe (relative b)) : Set Phase) from d)
  refine Or.inr (c b j ?_)
  intro g u
  have t : f*g∈equationsOf (S∪T) := by
    rintro _ ⟨x,l,rfl⟩
    rw [map_mul]
    rcases l with l|l
    · rw [i _ (Set.mem_image_of_mem relative l),zero_mul]
    rw [u _ (Set.mem_image_of_mem relative l),mul_zero]
  exact ((RingHom.ker_isPrime _).mem_or_mem (k t)).resolve_left y

lemma finite (l : G.Finite) (d : ∀ S∈G, determined m S) :
    determined m (⋃₀ G) := by
  induction G, l using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    intro b _ k
    have v : (1:Phase)∈equationsOf (∅ : Set Snapshot) := by
      rintro _ ⟨_,i,_⟩
      exact i.elim
    exact (RingHom.ker_isPrime _).one_notMem (k v) |>.elim
  | @insert T G _ _ ih =>
    rw [Set.sUnion_insert]
    exact union (d _ (Set.mem_insert _ _)) (ih fun S i => d S (Set.mem_insert_of_mem _ i))

end
end Three.ApsisBlocks
