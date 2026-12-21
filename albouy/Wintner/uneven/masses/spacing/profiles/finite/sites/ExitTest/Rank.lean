module

public import ExitTest.Coefficients

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}


abbrev Index (ι : Type) := (ι×ι) ⊕ (ι×ι)

def bundle {ι A : Type} [Sub A] (u b : Row ι A) : Matrix (Index ι) Idx A :=
  Matrix.of (Sum.elim (fun p => u p.1-u p.2) (fun p => b p.1-b p.2))

def rankTest (ι : Type) [Fintype ι] : Algebraic ι :=
  let A:=bundle (ι:=ι) (A:=Algebraic ι) (fun i k => MvPolynomial.X (U i k))
    (fun i k => MvPolynomial.X (Y i k))
  (Aᵀ * A).det

lemma read_rank :
    MvPolynomial.aeval (data m u b) (rankTest ι) =
      ((bundle u b)ᵀ * bundle u b).det := by
  unfold rankTest
  dsimp only
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply,bundle,Function.swap,Fintype.sum_sum_type,data]

lemma rank_iff (m : ι→ℝ) (u b : Row ι ℝ) :
    MvPolynomial.aeval (data m u b) (rankTest ι)=0 ↔ Common u b := by
  have k (n : V ℝ) : ((bundle u b)ᵀ * bundle u b) *ᵥ n=0 ↔
      (∀ i j, (u i-u j) ⬝ᵥ n = 0) ∧ (∀ i j, (b i-b j) ⬝ᵥ n = 0) := by
    rw [←Matrix.mulVec_mulVec]
    constructor
    · intro a
      have e := congrArg (dotProduct n) a
      rw [Matrix.dotProduct_mulVec,dotProduct_zero,Matrix.vecMul_transpose,
        dotProduct_self_eq_zero] at e
      exact ⟨fun i j => congrFun e (.inl (i,j)),fun i j => congrFun e (.inr (i,j))⟩
    · rintro ⟨p,q⟩
      have w : bundle u b *ᵥ n=0 := by
        funext e
        cases e with
        | inl a => exact p a.1 a.2
        | inr a => exact q a.1 a.2
      rw [w,Matrix.mulVec_zero]
  simp only [read_rank,Common,←Matrix.exists_mulVec_eq_zero_iff,k]

end ExitTest
