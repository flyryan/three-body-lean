import SixFieldReal

/-! At fixed nonzero angular momentum there are only countably many prime height-six families. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


theorem count_ideals (m : Data) (h : ℝ) (ℓ : V ℝ) : (ideals m h ℓ).Countable :=
  (count m h ℓ).mono (fun _ k => equation_set k)

theorem count_families (m : Data) (h : ℝ) (ℓ : V ℝ) : (loci m h ℓ).Countable := by
  apply ((count_ideals m h ℓ).image (fun P => m.restore '' Zeros P)).mono
  exact fun S k => ⟨equationsOf S,identify k.1,restore k⟩

theorem nonzero (m : Data) (h : ℝ) {ℓ : V ℝ} (l : ℓ≠0) :
    {S | S ⊆ m.shell h ℓ ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
      (cartEquations S).IsPrime ∧ (cartEquations S).height=6}.Countable := by
  apply (count_families m h ℓ).mono
  rintro S ⟨s,u,c,p,t⟩
  exact ⟨⟨s,u,p,t,.inl l⟩,c⟩

theorem finite_description (k : S∈loci m h ℓ) :
    ∃ s : Set Phase, s.Finite ∧ s ⊆ (small m h ℓ : Set Phase) ∧
      Ideal.span s=equationsOf S ∧
      ∀ r : Snapshot, m.Valid r →
        (r∈S ↔ ∀ f∈s, observe (relative r) f=0) := by
  obtain ⟨s,g,d,t⟩ := finitary (equation_set (identify k.1))
  refine ⟨s,g,d,t,?_⟩
  intro r v
  constructor
  · intro e f u
    have b : f∈equationsOf S := by rw [←t]; exact Ideal.subset_span u
    exact b _ (Set.mem_image_of_mem _ e)
  intro e
  have b : Ideal.span s ≤ RingHom.ker (observe (relative r)) :=
    Ideal.span_le.mpr (fun _ x => e _ x)
  rw [t] at b
  have y : relative r∈Zeros (equationsOf S) := ⟨r.1.admissible.mpr v.1,fun _ u => b u⟩
  exact restore k ▸ (show r∈m.restore '' Zeros (equationsOf S) from
    ⟨relative r,y,m.restore_rel v⟩)

end
end Three.SixField
