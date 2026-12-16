module

public import ThreeBody.SpatialTurningDegree

/-! # A degree bound for projecting two equations to one parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {f g : ℝ[X][X]} {a b m n : ℕ}

/-- A column from a shifted copy of `g` has budget `b + shift`.
Columns from `f` have budget `a + shift`. -/
def column (a b m n : ℕ) (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i => b+i.val) (fun i => a+i.val)

lemma column_sum (a b m n : ℕ) :
    (∑ j, column a b m n j) + m*n =
      (∑ j : Fin (m+n), j.val) + m*b + n*a := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun j : Fin (m+n) => j.val)]
  simp [column, Finset.sum_add_distrib]
  ring

lemma column_term (hf : Grade f a) (hg : Grade g b)
    (i j : Fin (m+n)) (hn : sylvester f g m n i j ≠ 0) :
    (sylvester f g m n i j).natDegree + i.val ≤ column a b m n j := by
  induction j using Fin.addCases
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, column] at *
    split at hn
    next h =>
      rw [ite_eq_left h]
      have hl := h.1
      have hh := hg _ hn
      omega
    next => exact (hn rfl).elim
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, column] at *
    split at hn
    next h =>
      rw [ite_eq_left h]
      have hl := h.1
      have hh := hf _ hn
      omega
    next => exact (hn rfl).elim

/-- The row indices in a determinant term are a permutation.
Subtracting their sum saves exactly `m*n` degrees. -/
lemma projection_degree (hf : Grade f a) (hg : Grade g b) (m n : ℕ) :
    (resultant f g m n).natDegree ≤ m*b+n*a-m*n := by
  rw [resultant, Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro σ _
  let L := fun j => sylvester f g m n (σ j) j
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  change (∏ j, L j).natDegree ≤ _
  by_cases hp : ∏ j, L j = 0
  · simp [hp]
  refine (natDegree_prod_le _ L).trans ?_
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j hj =>
    column_term hf hg (σ j) j (Finset.prod_ne_zero_iff.mp hp j hj))
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => i.val)] at he
  have hc := column_sum a b m n
  unfold L
  omega

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
