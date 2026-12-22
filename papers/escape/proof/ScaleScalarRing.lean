import ScaleFinishFamily

/-! Track fields of definition without assuming any particular polynomial representative. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}

/-- Polynomials generated over a prescribed field of scalar inputs. -/
def over (K : Subfield ℝ) (α : Type) : Subring (MvPolynomial α ℝ) :=
  Subring.closure ((C '' (K : Set ℝ)) ∪ Set.range X)

theorem const_mem {x : ℝ} (h : x ∈ K) : C x ∈ over K α :=
  Subring.subset_closure (Or.inl ⟨_,h,rfl⟩)

theorem var_mem (K : Subfield ℝ) (i : α) : X i ∈ over K α :=
  Subring.subset_closure (Or.inr ⟨_,rfl⟩)

theorem over_induction {f : MvPolynomial α ℝ} (h : f ∈ over K α)
    {A : MvPolynomial α ℝ → Prop}
    (a : ∀ x ∈ K, A (C x)) (b : ∀ i, A (X i))
    (s : ∀ p q, p ∈ over K α → q ∈ over K α → A p → A q → A (p+q))
    (u : ∀ p, p ∈ over K α → A p → A (-p))
    (t : ∀ p q, p ∈ over K α → q ∈ over K α → A p → A q → A (p*q)) : A f := by
  refine Subring.closure_induction (p:=fun z _ => A z) ?_ ?_ ?_ s u t h
  · rintro _ (⟨x,j,rfl⟩|⟨i,rfl⟩)
    · exact a x j
    · exact b i
  · simpa only [map_zero] using a 0 (zero_mem K)
  · simpa only [map_one] using a 1 (one_mem K)

def phase (K : Subfield ℝ) : Subring Phase := (over K Symbols).map fromSymbols

theorem phase_var (K : Subfield ℝ) (i : Symbols) : symbols i ∈ phase K :=
  ⟨X i,var_mem K i,eval₂Hom_X' _ _ _⟩

theorem phase_const {x : ℝ} (h : x ∈ K) : C (line x) ∈ phase K :=
  ⟨C x,const_mem h,eval₂Hom_C _ _ _⟩

theorem length_mem (K : Subfield ℝ) (e : Edge) : C (ρ e) ∈ phase K := by
  simpa only [symbols,ix_nix] using phase_var K (.inr (.inr (.inl (nix e))))

theorem inverse_mem (K : Subfield ℝ) (e : Edge) : C (recip e) ∈ phase K := by
  simpa only [symbols,ix_nix] using phase_var K (.inr (.inr (.inr (nix e))))

end
end Three.ScaleScalar
