import ThinFinal
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Input independence survives algebraic coefficients on any finite support. -/
namespace Three.Seven
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}
  {ι : Type} {v : ι → Phase} {y : ι → ℝ}


open MvPolynomial
open scoped BigOperators

theorem weights (i : AlgebraicIndependent (base m h ℓ) y) (t : Finset (ι →₀ ℕ))
    (u : (ι →₀ ℕ) → ℝ) (a : ∀ j∈t, IsAlgebraic (base m h ℓ) (u j))
    (z : ∑ j∈t, u j * j.prod (fun k b => y k ^ b)=0) : ∀ j∈t, u j=0 := by
  classical
  let A := Subalgebra.algebraicClosure (base m h ℓ) ℝ
  let c : (ι →₀ ℕ) → A := fun j => if h : j∈t then ⟨u j,a j h⟩ else 0
  have e (j) (b : j∈t) : (c j : ℝ)=u j := by simp [c,b]
  have y' : AlgebraicIndependent A y := i.subalgebraAlgebraicClosure
  have g : (∑ j∈t, MvPolynomial.monomial j (c j))=0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp y')
    rw [map_sum,map_zero,←z]
    refine Finset.sum_congr rfl (fun j b => ?_)
    rw [aeval_monomial]
    change (c j : ℝ)*_=_
    rw [e j b]
  intro j b
  have g' := congrArg (fun p : MvPolynomial ι A => p.coeff j) g
  have f : c j=0 := by simpa [coeff_sum,coeff_monomial,b] using g'
  rw [←e j b,f]
  rfl

end
end Three.Seven
