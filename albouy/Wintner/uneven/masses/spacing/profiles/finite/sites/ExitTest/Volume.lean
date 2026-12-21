module

public import ExitTest.Physical
public import Beam.Pluck
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

open Beam
def rows {ι A : Type} [Sub A] (u : Row ι A) : Matrix (ι×ι) Idx A :=
  Matrix.of fun p => u p.1-u p.2

def test (ι : Type) [Fintype ι] : Algebraic ι :=
  let A:=rows (ι:=ι) (A:=Algebraic ι) (fun i k => MvPolynomial.X (U i k))
  (Aᵀ * A).det

lemma gram (u : Row ι ℝ) :
    leanOn u ↔ ((rows u)ᵀ * rows u).det=0 := by
  have k (n : V ℝ) : ((rows u)ᵀ * rows u) *ᵥ n=0 ↔
      ∀ i j, (u i-u j) ⬝ᵥ n = 0 := by
    rw [←Matrix.mulVec_mulVec]
    constructor
    · intro a i j
      have e := congrArg (dotProduct n) a
      rw [Matrix.dotProduct_mulVec,dotProduct_zero,Matrix.vecMul_transpose,
        dotProduct_self_eq_zero] at e
      exact congrFun e (i,j)
    · intro a
      have w : rows u *ᵥ n=0 := funext fun p => a p.1 p.2
      rw [w,Matrix.mulVec_zero]
  simp only [leanOn,←Matrix.exists_mulVec_eq_zero_iff,k]

omit [Fintype ι] in
lemma scaling (a : Row ι ℝ) {t : ℝ} (z : 0<t) :
    leanOn (t⁻¹ • a) ↔ leanOn a := by
  simp only [leanOn,Pi.smul_apply,←smul_sub,smul_dotProduct,smul_eq_mul,mul_eq_zero,
    inv_eq_zero,z.ne',false_or]

lemma mapped (z : Name ι → ℝ) :
    MvPolynomial.aeval z (test ι) =
      ((rows (fun i k => z (U i k)))ᵀ * rows (fun i k => z (U i k))).det := by
  unfold test
  dsimp only
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply,rows,Function.swap]

lemma flat_eval (m : ι→ℝ) (q v : ℝ → Row ι ℝ) (u : Row ι ℝ) {t : ℝ} (z : 0<t) :
    MvPolynomial.aeval (actual m q v u t) (test ι)=0 ↔ leanOn (q t) := by
  rw [mapped,←gram]
  exact scaling _ z

end ExitTest
