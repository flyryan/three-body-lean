module

public import LineOpen.Stable

@[expose] public section
noncomputable section
namespace MassPath
open LineOpen Four Set Filter Topology
open scoped Matrix Classical

open Polynomial
abbrev Triple := Fin 3→ℝ

def segment (x y : Triple) (t : ℝ) : Triple := fun i=>x i+(y i-x i)*t

def line (x y : Triple) (i : Fin 3) : Polynomial ℝ :=
  C (x i)+C (y i-x i)*X

def restrict (P : Equation) (x y : Triple) : Polynomial ℝ :=
  MvPolynomial.eval₂ C (line x y) (P.map (algebraMap ℚ ℝ))

lemma line_substitution (P : Equation) (x y : Triple) (t : ℝ) :
    (restrict P x y).eval t=MvPolynomial.aeval (segment x y t) P := by
  rw [restrict,MvPolynomial.aeval_def,←MvPolynomial.eval_map (algebraMap ℚ ℝ)]
  change _ = MvPolynomial.eval₂ (RingHom.id ℝ) _ _
  rw [MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq]
  simp [line,segment,eval_finsetSum,eval_prod]

lemma at_origin (P : Equation) (x y : Triple) :
    (restrict P x y).eval 0=MvPolynomial.aeval x P := by
  rw [line_substitution,show segment x y 0=x by funext i;simp [segment]]

lemma linear (x y : Triple) (i) : (line x y i).natDegree≤1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem control (P : Equation) (x y : Triple) :
    (restrict P x y).natDegree ≤ degree P := by
  let p:=P.map (algebraMap ℚ ℝ)
  rw [restrict,MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd=>?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans <|
    le_trans ?_ (MvPolynomial.le_totalDegree (p:=p) hd)
  exact Finset.sum_le_sum fun i _=>natDegree_pow_le.trans <|
    mul_le_of_le_one_right (Nat.zero_le _) (linear _ _ i)

end MassPath
