import SixFieldDescend

/-! There are only countably many ideals that descend to the physical parameter field. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


lemma closure_count {A : Type} [CommRing A] {s : Set A} (k : s.Countable) :
    Countable (Subring.closure s) := by
  let := k.to_subtype
  have : Countable (MvPolynomial (Option s) ℤ) := by
    rw [←Cardinal.mk_le_aleph0_iff, MvPolynomial.cardinalMk_eq_max]
    simp
  let g : Option s → A := fun x => (x.map Subtype.val).getD 0
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom A) g
  have h : Subring.closure s ≤ φ.range := by
    apply Subring.closure_le.mpr
    intro x hx
    exact ⟨MvPolynomial.X (some (⟨x,hx⟩ : s)),MvPolynomial.eval₂Hom_X' _ _ _⟩
  exact ((Set.countable_range φ).mono (show (Subring.closure s:Set A) ⊆ Set.range φ from h)).to_subtype

lemma base_count (m : Data) (h : ℝ) (ℓ : V ℝ) : Countable (base m h ℓ) := by
  apply closure_count
  exact (by simp : ({m.G,m.m₁,m.m₂,m.m₃,h} : Set ℝ).Finite).countable.union (Set.countable_range ℓ)

lemma small_count (m : Data) (h : ℝ) (ℓ : V ℝ) : Countable (small m h ℓ) := by
  let := base_count m h ℓ
  apply closure_count
  exact (Set.countable_range symbols).union ((Algebraic.countable (base m h ℓ) ℝ).image sc)

lemma finitary (x : P=descended m h ℓ P) :
    ∃ s : Set Phase, s.Finite ∧ s ⊆ (small m h ℓ : Set Phase) ∧ Ideal.span s=P := by
  let := phase_noetherian
  obtain ⟨s,y,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=Phase)
    {f∈P | f∈small m h ℓ}).mp (IsNoetherian.noetherian _)
  exact ⟨s,s.finite_toSet,fun _ v => (y v).2,e.symm.trans x.symm⟩

theorem count (m : Data) (h : ℝ) (ℓ : V ℝ) :
    {P | P=descended m h ℓ P}.Countable := by
  have k : Set.Countable (small m h ℓ : Set Phase) := small_count m h ℓ
  apply ((Set.countable_ofPred_finite_subset k).image Ideal.span).mono
  intro P p
  obtain ⟨s,f,u,e⟩ := finitary p
  exact ⟨s,⟨f,u⟩,e⟩

end
end Three.SixField
