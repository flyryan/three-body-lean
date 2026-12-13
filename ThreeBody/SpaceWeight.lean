module

public import ThreeBody.SpaceWeightDivide

/-! # Executable rational coefficients for the field samples -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial
namespace Samples

def weightDen (m j : ℕ) : ℤ :=
  ∏ i ∈ (Finset.range m).erase j, ((j:ℤ) - i)

def weightUsing (row : Array ℤ) (n j : ℕ) : ℚ :=
  weightNumerator row n (10*n+1) j / (weightDen (10*n+1) j : ℚ)

/-- A single interpolation weight. The function is total at n=0 and at
indices outside the interpolation set. -/
def weight (n j : ℕ) : ℚ := weightUsing (weightRow n (10*n+1)) n j

/-- Generate the whole row with just one shared polynomial product. -/
def weightTable (n : ℕ) : Array ℚ :=
  let row := weightRow n (10*n+1)
  Array.ofFn (fun j : Fin (10*n+1) => weightUsing row n j)

lemma weightDen_cast (m j : ℕ) :
    (weightDen m j:ℚ) = ∏ i ∈ (Finset.range m).erase j, ((j:ℚ) - i) := by
  simp [weightDen]

theorem weight_eq (n j : ℕ) : weight n j = sampleWeight n j := by
  have h : Lagrange.basis (nodes n) (fun i : ℕ => (i:ℚ)) j =
      C (weightDen (10*n+1) j:ℚ)⁻¹ *
        ∏ i ∈ (Finset.range (10*n+1)).erase j, (Polynomial.X - C (i:ℚ)) := by
    simp only [Lagrange.basis,nodes,Lagrange.basisDivisor,
      Finset.prod_mul_distrib,weightDen_cast,← Finset.prod_inv_distrib,map_prod]
  rw [weight,weightUsing,weightNumerator_eq,sampleWeight,h,coeff_C_mul,div_eq_inv_mul]

lemma weightTable_size (n : ℕ) : (weightTable n).size = 10*n+1 := by
  simp [weightTable]

theorem weightTable_eq (n j : ℕ) (hj : j < 10*n+1) :
    (weightTable n).getD j 0 = sampleWeight n j := by
  rw [weightTable,weight_getD _ hj,← weight_eq]
  rfl

theorem weightTable_mem {n j : ℕ} (hj : j ∈ nodes n) :
    (weightTable n).getD j 0 = sampleWeight n j :=
  weightTable_eq _ _ (Finset.mem_range.mp hj)

end Samples

end ThreeBody.Space
