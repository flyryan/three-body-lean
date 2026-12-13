module

public import ThreeBody.SpaceJet

/-! # Rational coefficient extraction at integer interpolation nodes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial

def nodes (n : ℕ) := Finset.range (10*n+1)

/-- Exact rational weights. Each weight depends only on the requested
order and the chosen integer node. -/
def sampleWeight (n j : ℕ) : ℚ :=
  (Lagrange.basis (nodes n) (fun i : ℕ => (i:ℚ)) j).coeff n

lemma sampleWeight_complex (n j : ℕ) :
    (sampleWeight n j : ℂ) =
      (Lagrange.basis (nodes n) (fun i : ℕ => (i:ℂ)) j).coeff n := by
  have he :
      Polynomial.map (Rat.castHom ℂ) (Lagrange.basis (nodes n) (fun i : ℕ => (i:ℚ)) j) =
      Lagrange.basis (nodes n) (fun i : ℕ => (i:ℂ)) j := by
    simp [Lagrange.basis,Lagrange.basisDivisor,Polynomial.map_prod]
  rw [← he,coeff_map]
  rfl

lemma nodes_inj (n : ℕ) : Set.InjOn (fun i : ℕ => (i:ℂ)) (nodes n : Set ℕ) :=
  fun _ _ _ _ h => Nat.cast_injective (R := ℂ) h

lemma node_bound {n : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ 10*n) :
    p.degree < ((nodes n).card : WithBot ℕ) := by
  apply degree_le_natDegree.trans_lt
  rw [nodes,Finset.card_range]
  exact_mod_cast Nat.lt_succ_of_le h

theorem field_sample_formula {n : ℕ} (p : ℂ[X]) (h : p.natDegree ≤ 10*n) :
    p.coeff n = ∑ j ∈ nodes n, (sampleWeight n j:ℂ) * p.eval (j:ℂ) := by
  have he := Lagrange.eq_interpolate (nodes_inj n) (node_bound h)
  calc
    p.coeff n = (Lagrange.interpolate (nodes n) (fun j : ℕ => (j:ℂ))
        (fun i => p.eval (i:ℂ))).coeff n := congrArg (fun q : ℂ[X] => q.coeff n) he
    _ = _ := by
      rw [Lagrange.interpolate_apply,finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_C_mul,sampleWeight_complex,mul_comm]

end ThreeBody.Space
