import ChainRule
import Mathlib.RingTheory.Polynomial.Basic

/-! A finite algebra presentation guarantees a finite system of
linear differential equations for an invariant ideal. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

def ix : Fin 3 → Edge := ![.x,.y,.z]
def nix : Edge → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2
lemma ix_nix (e) : ix (nix e)=e := by cases e <;> rfl

abbrev Symbols := Idx ⊕ Idx ⊕ Fin 3 ⊕ Fin 3
def symbols : Symbols → Phase
  | .inl i => C (Q i)
  | .inr (.inl i) => X i
  | .inr (.inr (.inl i)) => C (ρ (ix i))
  | .inr (.inr (.inr i)) => C (recip (ix i))
def fromSymbols : MvPolynomial Symbols ℝ →+* Phase :=
  eval₂Hom (C.comp (pos.comp C)) symbols

lemma onto : Function.Surjective fromSymbols := by
  have h (i) : symbols i ∈ fromSymbols.range :=
    ⟨X i,eval₂Hom_X' _ _ _⟩
  intro p
  refine Data.phase_generated fromSymbols.range (fun r => ⟨C r,eval₂Hom_C _ _ _⟩)
    (fun i => h (.inl i)) ?_ ?_ (fun i => h (.inr (.inl i))) p
  · intro e;rw [←ix_nix e];exact h (.inr (.inr (.inl (nix e))))
  · intro e;rw [←ix_nix e];exact h (.inr (.inr (.inr (nix e))))

theorem phase_noetherian : IsNoetherianRing Phase :=
  isNoetherianRing_of_surjective _ _ fromSymbols onto

/-- The vector of generators has derivative A times itself. -/
structure Equations (m : Data) (I : Ideal Phase) where
  n : ℕ
  f : Fin n → Phase
  a : Fin n → Fin n → Phase
  gens : Ideal.span (Set.range f)=I
  dif (i) : m.derivative (f i)=∑ j, a i j*f j

lemma Data.equations (m : Data) {I} (h : m.Invariant I) : Nonempty (Equations m I) := by
  let := phase_noetherian
  obtain ⟨n,f,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have u : Ideal.span (Set.range f)=I := gen
  have g (i) : m.derivative (f i)∈Ideal.span (Set.range f) := by
    rw [u]
    apply h
    rw [←u]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.mp (g i)
  exact ⟨⟨n,f,a,u,fun i => (ha i).symm⟩⟩

#print axioms Data.equations
end
end Three.RealPhase
