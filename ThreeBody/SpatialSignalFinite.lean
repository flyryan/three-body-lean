module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # A uniform finite test for vanishing in a finitely generated algebra of observables -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

/-- Stabilization is uniform in all evaluations, including evaluations at
singular points and their limits. Only the chosen sequence matters. -/
theorem finite_ideal {R : Type} [CommRing R] [IsNoetherianRing R] (b : ℕ → R) :
    ∃ n : ℕ, ∀ J : Ideal R, (∀ i ≤ n, b i ∈ J) → ∀ i, b i ∈ J := by
  let C : ℕ →o Ideal R :=
    ⟨fun k => Ideal.span (b '' Iic k),
      fun _ _ h => Ideal.span_mono (image_mono (Iic_subset_Iic.mpr h))⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance C
  refine ⟨n,fun J h i => ?_⟩
  have hh : C n ≤ J := Ideal.span_le.mpr (by
    rintro _ ⟨k,hk,rfl⟩
    exact h _ hk)
  apply hh
  rw [hn (max n i) (le_max_left _ _)]
  exact Ideal.subset_span ⟨i,mem_Iic.mpr (le_max_right n i),rfl⟩

variable {U : Type} {s : Set (U → ℝ)}

/-- The points may range over an arbitrary set. No topology on U is used. -/
theorem finite_zero (hs : s.Finite) (b : ℕ → U → ℝ)
    (hb : ∀ i, b i ∈ Algebra.adjoin ℝ s) :
    ∃ n : ℕ, ∀ x, (∀ i ≤ n, b i x = 0) → ∀ i, b i x = 0 := by
  let A := Algebra.adjoin ℝ s
  let _ : Algebra.FiniteType ℝ A := Algebra.FiniteType.adjoin_of_finite hs
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℝ A
  obtain ⟨n,hn⟩ := finite_ideal (fun i => (⟨b i,hb i⟩ : A))
  refine ⟨n,fun x h => ?_⟩
  let ψ : A →+* ℝ := (Pi.evalRingHom (fun _ : U => ℝ) x).comp A.val.toRingHom
  exact hn (RingHom.ker ψ) h

end ThreeBody.Space.Signal
