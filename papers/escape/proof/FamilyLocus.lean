import TraceFinal

/-! Work with the algebraic closure relative to the regular physical
energy level. This also makes the new families algebraic on energy. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {ℓ : V ℝ}

def locus (m : Data) (S : Set Snapshot) : Set Snapshot :=
  {r | m.Valid r ∧ equationsOf S≤RingHom.ker (observe (relative r))}

lemma vanishes {r} (k : r∈S) :
    equationsOf S≤RingHom.ker (observe (relative r)) := by
  exact fun _ t => t _ (Set.mem_image_of_mem _ k)

lemma sub (s : S ⊆ m.shell h ℓ) : S ⊆ locus m S :=
  fun _ k => ⟨(s k).1,vanishes k⟩

lemma level (s : S ⊆ m.shell h ℓ) : locus m S ⊆ m.shell h ℓ :=
  fun _ k => (Frame.level_zero k.1).mp ((level_below s).trans k.2)

lemma zeros (m : Data) (S) : Zeros (equationsOf S)=relative '' locus m S :=
  Frame.exact_locus (m:=m) (fun _ t => t.1)
    (fun _ k => ⟨fun v => ⟨k,v⟩,fun y => y.2⟩)

lemma equations (s : S ⊆ m.shell h ℓ) : equationsOf (locus m S)=equationsOf S := by
  refine le_antisymm (fun _ a _ b => a _ (Set.image_mono (sub s) b)) ?_
  rintro f k _ ⟨r,j,rfl⟩
  exact j.2 k

lemma cart (s : S ⊆ m.shell h ℓ) : cartEquations (locus m S)=cartEquations S := by
  rw [cart_comap (m:=m) (S:=locus m S) (fun _ k => k.1),
    cart_comap (m:=m) (S:=S) (fun _ k => (s k).1),equations s]

lemma closed (s : S ⊆ m.shell h ℓ) : m.algebraicOnEnergy h (locus m S) :=
  (same_locus (level s)).mpr (Frame.exact_vanish (zeros m S))

lemma persists (s : S ⊆ m.shell h ℓ) (u : m.Persists S) : m.Persists (locus m S) := by
  apply (set_iff (S:=locus m S) (m:=m) (fun _ j => j.1) (physical_closed (level s) (closed s))).mpr
  rw [equations s]
  exact invariant_set (fun _ k => (s k).1) u

lemma equal (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S) : locus m S=S := by
  apply Set.Subset.antisymm _ (sub s)
  intro r k
  have b : relative r∈relative '' S := by
    rw [←physical_closed s c]
    exact ⟨r.1.admissible.mpr k.1.1,k.2⟩
  obtain ⟨x,j,e⟩ := b
  have l := congrArg m.restore e
  rw [m.restore_rel (s j).1,m.restore_rel k.1] at l
  exact l ▸ j

lemma antitone (i : S ⊆ T) : equationsOf T≤equationsOf S :=
  fun _ k _ j => k _ (Set.image_mono i j)

end
end Three.RealPhase.Data.Family
