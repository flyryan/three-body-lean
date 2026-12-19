module

public import Horizon.Vertical

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

def base (u : Row Label ℝ) : Matrix Idx Idx ℝ := Matrix.of (fun i => u i.succ - u 0)

/-- A spatial direction gives a three-entry row, measured relative to body zero. -/
def row (u : Row Label ℝ) (n : V ℝ) : V ℝ := base u *ᵥ n

lemma row_entry (u : Row Label ℝ) (n : V ℝ) (i : Idx) :
    row u n i=(u i.succ-u 0) ⬝ᵥ n := rfl

lemma row_entry' (u : Row Label ℝ) (n : V ℝ) (i : Idx) :
    row u n i=u i.succ ⬝ᵥ n - u 0 ⬝ᵥ n := sub_dotProduct (u i.succ) (u 0) n

lemma row_add (u : Row Label ℝ) (x y : V ℝ) : row u (x+y)=row u x+row u y :=
  Matrix.mulVec_add _ _ _

lemma row_scale (u : Row Label ℝ) (x : V ℝ) (s : ℝ) : row u (s • x)=s • row u x :=
  Matrix.mulVec_smul _ _ _

lemma row_scale_left (u : Row Label ℝ) (x : V ℝ) (s : ℝ) :
    row (s • u) x=s • row u x := by
  funext i
  simp only [row_entry',Pi.smul_apply,smul_dotProduct,smul_sub]

lemma row_eq : row u n=0 ↔ ∀ i, u i ⬝ᵥ n=u 0 ⬝ᵥ n := by
  constructor
  · intro h i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have k := congrFun h i
      rwa [row_entry',Pi.zero_apply,sub_eq_zero] at k
  intro e
  funext i
  rw [row_entry',e,sub_self]
  rfl

lemma row_iff : row u n=0 ↔ ∀ i j, (u i-u j) ⬝ᵥ n=0 := by
  rw [row_eq]
  constructor
  · intro h i j
    rw [sub_dotProduct,h i,h j,sub_self]
  intro h i
  rw [←sub_eq_zero,←sub_dotProduct]
  exact h i 0

def Flat (u : Row Label ℝ) := ∃ n : V ℝ, n≠0 ∧ ∀ i j, (u i-u j) ⬝ᵥ n=0

lemma flat_iff : Flat u ↔ (base u).det=0 := by
  simp only [Flat,←Matrix.exists_mulVec_eq_zero_iff,←row_iff,row]

def tri {R : Type} [CommRing R] (x y z : V R) := x ⬝ᵥ y ⨯₃ z

lemma tri_rows (u : Row Label ℝ) (x y z : V ℝ) :
    tri (row u x) (row u y) (row u z)=tri x y z*(base u).det := by
  rw [tri,tri,triple_product_eq_det,triple_product_eq_det,←Matrix.det_transpose (base u)]
  refine Eq.trans ?_ (Matrix.det_mul (Matrix.of ![x,y,z]) (base u)ᵀ)
  apply congrArg Matrix.det
  ext i j
  fin_cases i
  · exact dotProduct_comm (base u j) x
  · exact dotProduct_comm (base u j) y
  · exact dotProduct_comm (base u j) z

lemma Flat.vanish (h : Flat u) (x y z : V ℝ) : tri (row u x) (row u y) (row u z)=0 := by
  rw [tri_rows,flat_iff.mp h,mul_zero]

lemma Flat.scaled (h : Flat u) (s : ℝ) : Flat (s • u) := by
  obtain ⟨n,d,e⟩ := h
  exact ⟨n,d,row_iff.mp (by rw [row_scale_left,row_iff.mpr e,smul_zero])⟩

end Horizon
