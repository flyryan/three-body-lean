module

public import ThreeBody.SpaceJetSum
public import ThreeBody.SpaceComplexField

/-! # Polynomial substitution of a finite prefix into the complex vector field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial
variable {n d : ℕ} {P : Coord → ℂ[X]} {F : ℂ → ComplexState}

def polyForm (A : Sphere [×d]→L[ℝ] Sphere) (P : Coord → ℂ[X]) (i : Coord) : ℂ[X] :=
  ∑ j : Fin d → Coord, C (encode (A (fun k => basisEntry (j k))) i) * ∏ k, P (j k)

lemma complexForm_entry (A : Sphere [×d]→L[ℝ] Sphere) (v : ComplexState) (i : Coord) :
    complexForm A (fun _ => v) i =
      ∑ j : Fin d → Coord, encode (A (fun k => basisEntry (j k))) i * ∏ k, v (j k) := by
  simp only [complexForm_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma polyForm_fits (A : Sphere [×d]→L[ℝ] Sphere)
    (hf : ∀ i, Fits n (fun z => F z i) (P i)) (i : Coord) :
    Fits n (fun z => complexForm A (fun _ => F z) i) (polyForm A P i) := by
  let c : (Fin d → Coord) → ℂ := fun j => encode (A (fun k => basisEntry (j k))) i
  have hm (j : Fin d → Coord) : Fits n (fun z => c j * ∏ k, F z (j k))
      (C (c j) * ∏ k, P (j k)) := by
    exact (Fits.constant n (c j)).mul (Fits.prod (s := Finset.univ)
      (f := fun k z => F z (j k)) (p := fun k => P (j k)) (fun k _ => hf (j k)))
  have hs := Fits.sum (s := Finset.univ) (n := n)
    (f := fun (j : Fin d → Coord) z => c j * ∏ k, F z (j k))
    (p := fun j => C (c j) * ∏ k, P (j k)) (fun j _ => hm j)
  simp only [complexForm_entry]
  exact hs

lemma polyForm_degree (A : Sphere [×d]→L[ℝ] Sphere)
    (hP : ∀ i, (P i).natDegree ≤ n) (i : Coord) :
    (polyForm A P i).natDegree ≤ d*n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine ((natDegree_C_mul_le _ _).trans (natDegree_prod_le _ _)).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hP (j k))

lemma polyForm_eval (A : Sphere [×d]→L[ℝ] Sphere) (P : Coord → ℂ[X]) (i : Coord) (z : ℂ) :
    (polyForm A P i).eval z = complexForm A (fun _ => fun k => (P k).eval z) i := by
  simp only [polyForm,eval_finsetSum,eval_mul,eval_C,eval_prod,complexForm_entry]

def polyField (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere)
    (P : Coord → ℂ[X]) (i : Coord) : ℂ[X] := polyForm A P i + polyForm B P i

variable (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere)

lemma polyField_fits (hf : ∀ i, Fits n (fun z => F z i) (P i)) (i : Coord) :
    Fits n (fun z => complexField A B (F z) i) (polyField A B P i) :=
  (polyForm_fits A hf i).add (polyForm_fits B hf i)

lemma polyField_degree (hP : ∀ i, (P i).natDegree ≤ n) (i : Coord) :
    (polyField A B P i).natDegree ≤ 10*n := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (polyForm_degree B hP i))
  exact (polyForm_degree A hP i).trans (by omega)

lemma polyField_eval (P : Coord → ℂ[X]) (i : Coord) (z : ℂ) :
    (polyField A B P i).eval z = complexField A B (fun k => (P k).eval z) i := by
  rw [polyField,eval_add,polyForm_eval,polyForm_eval]
  rfl

end ThreeBody.Space
