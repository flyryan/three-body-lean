import ThinMinimal

/-! The support reduction only requires stability under the scalar variations. -/
namespace Three.Thin
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}

variable (x : fixed m h ℓ P)
include x

theorem algebraic (t : Finset Power) (u : Power → ℝ) (z : SixField.expression t u∈P) :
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
    · rw [←SixField.remove l n]
      exact ih _ (Finset.erase_ssubset l) _ (by rwa [SixField.remove l n])
    by_cases a : ∀ j∈t, IsAlgebraic (base m h ℓ) (u j / u i)
    · exact SixField.arithmetic _ n z a
    push Not at a
    obtain ⟨j,k,g⟩ := a
    obtain ⟨δ,d,f⟩ := Parameter.choose _ g
    obtain ⟨D,a⟩ := SixField.lift d.law (m:=m) (h:=h) (ℓ:=ℓ) f
    have t' := x _ _ _ d f a _ (normalize i z)
    rw [SixField.even a] at t'
    exact SixField.split z t' l k (show δ (u i/u i)=0 by rw [div_self n,d.law.one]) d.one ih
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
  exact algebraic x _ _ l


end
end Three.Thin
