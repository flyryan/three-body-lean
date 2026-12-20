import SixFieldCancel

/-! Induction on support expresses every invariant equation using only algebraic coefficients. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {t : Finset Power} {i j : Power} {u w : Power → ℝ}


variable (p : P.IsPrime) (height : P.height=6) (v : m.joint h ℓ≤P)
  (r : m.Invariant P) (b : ℓ≠0 ∨ Horizontal P)
include p height v r b

theorem algebraic (t : Finset Power) (u : Power → ℝ) (z : expression t u∈P) :
    expression t u∈descended m h ℓ P := by
  classical
  suffices ∀ t : Finset Power, ∀ u, expression t u∈P → expression t u∈descended m h ℓ P from
    this t u z
  intro s
  refine Finset.strongInductionOn s ?_
  intro t ih u z
  by_cases e : t.Nonempty
  · obtain ⟨i,l⟩ := e
    by_cases n : u i=0
    · rw [←remove l n]
      exact ih _ (Finset.erase_ssubset l) _ (by rwa [remove l n])
    by_cases a : ∀ j∈t, IsAlgebraic (base m h ℓ) (u j / u i)
    · exact arithmetic _ n z a
    push Not at a
    obtain ⟨j,k,g⟩ := a
    obtain ⟨w,x,y,t'⟩ := lower p height v r b z n g
    exact split z t' l k x y ih
  rw [Finset.not_nonempty_iff_eq_empty.mp e,expression,Finset.sum_empty]
  exact Ideal.zero_mem _

theorem descent : P=descended m h ℓ P := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (fun _ t => t.1))
  intro f l
  obtain ⟨g,rfl⟩ := onto f
  have h' : fromSymbols g=expression g.support (fun i => g.coeff i) := by
    change MvPolynomial.eval₂ sc symbols g=_
    rw [MvPolynomial.eval₂_eq']
    rfl
  rw [h'] at l ⊢
  exact algebraic p height v r b _ _ l

end
end Three.SixField
