module

public import ExitTest.Ladder
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
noncomputable section
namespace ExitTest

open Set
variable {σ : Type}
abbrev Poly (σ : Type) := MvPolynomial σ ℚ
abbrev FieldLaw (σ : Type) := Derivation ℚ (Poly σ) (Poly σ)
variable {D : FieldLaw σ} {s : Poly σ}

/-- It is enough to check the shifted derivative condition on coordinates. -/
lemma coordinates (a : D s = -s) (h : ∀ i, Ready D s (MvPolynomial.X i)) (p : Poly σ) :
    Ready D s p := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    apply ready_zero
    exact D.map_algebraMap z
  | add _ _ r t => exact r.plus a t
  | mul_X _ i r => exact r.times a (h i)

/-- Only a finite initial segment is needed, independent of any evaluation. -/
structure Route (D : FieldLaw σ) (s p : Poly σ) where
  member : ℕ → Poly σ
  first : member 0=p
  link : ∀ i, Link D s (member i) (member (i+1))
  top : ℕ
  last : member (top+1) ∈ Ideal.span (member '' Iic top)

theorem closes [Finite σ] (a : D s = -s) (h : ∀ i, Ready D s (MvPolynomial.X i)) (p : Poly σ) :
    Nonempty (Route D s p) := by
  have x : ∀ u : Poly σ, ∃ v, Link D s u v := coordinates a h
  choose f hf using x
  let m : ℕ → Poly σ := fun i => f^[i] p
  let C : ℕ →o Ideal (Poly σ) :=
    ⟨fun n => Ideal.span (m '' Iic n),
     fun _ _ e => Ideal.span_mono (image_mono (Iic_subset_Iic.mpr e))⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance C
  refine ⟨m,rfl,?_,n,?_⟩
  · intro i
    simpa only [m,Function.iterate_succ_apply'] using hf (m i)
  · change m (n+1) ∈ C n
    rw [hn (n+1) n.le_succ]
    exact Ideal.subset_span ⟨n+1,mem_Iic.mpr le_rfl,rfl⟩

end ExitTest
