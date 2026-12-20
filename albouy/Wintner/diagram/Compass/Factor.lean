module

public import Compass.Gram

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
variable {A : Square ℝ}

lemma zero_diagonal (h : ∀ i,A i i≤0) (d : ∀ i,0≤A i i)
    (b : ∀ i j,A i j ^ 2 ≤ A i i * A j j) (i j : Idx) : A i j=0 := by
  have a:=b i j
  rw [le_antisymm (h i) (d i),zero_mul] at a
  exact sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))

lemma split_one (d : ∀ i,0≤A i i)
    (b : ∀ q i j,A q q*A i j=A q i*A q j) :
    ∃ x : V ℝ, ∀ i j,A i j=x i*x j := by
  by_cases y : ∃ q,0<A q q
  · obtain ⟨q,h⟩:=y
    refine ⟨fun i=>A q i/√(A q q),?_⟩
    intro i j
    rw [div_mul_div_comm,←sq,Real.sq_sqrt h.le,←b,h.ne'.isUnit.mul_div_cancel_left]
  push Not at y
  refine ⟨0,fun i j=>?_⟩
  simp only [Pi.zero_apply,mul_zero]
  have a:=b i j j
  rw [le_antisymm (y i) (d i),zero_mul] at a
  exact mul_self_eq_zero.mp a.symm

def residual (A : Square ℝ) (p : Idx) : Square ℝ :=
  Matrix.of fun i j => A p p*A i j-A p i*A p j

lemma split_minor (f : A.det=0) (s : ∀ i j,A i j=A j i) (p q i j : Idx) :
    residual A p q q * residual A p i j =
      residual A p q i * residual A p q j := by
  have e:=sub_det f ![p,q,i] ![p,q,j]
  rw [Matrix.det_fin_three] at e
  simp at e
  rw [s q p,s i p,s i q] at e
  simp only [residual,Matrix.of_apply]
  linear_combination A p p*e

/-- A positive semidefinite Gram matrix of three vectors with zero determinant
can be realized using two coordinates, including the zero- and one-dimensional cases. -/
theorem two_columns (f : A.det=0) (s : ∀ i j,A i j=A j i)
    (d : ∀ i,0≤A i i) (b : ∀ i j,A i j ^ 2 ≤ A i i * A j j) :
    ∃ x y : V ℝ, ∀ i j,A i j=x i*x j+y i*y j := by
  by_cases u : ∃ p,0<A p p
  · obtain ⟨p,h⟩:=u
    have a (i : Idx) : 0≤residual A p i i := sub_nonneg.mpr (by rw [←sq];apply b)
    obtain ⟨z,g⟩:=split_one a (split_minor f s p)
    refine ⟨fun i=>A p i/√(A p p),fun i=>z i/√(A p p),?_⟩
    intro i j
    rw [div_mul_div_comm,div_mul_div_comm,←add_div,←sq,Real.sq_sqrt h.le,←g,
      residual,Matrix.of_apply,add_sub_cancel, mul_div_cancel_left₀ _ h.ne']
  push Not at u
  exact ⟨0,0,fun i j=>by simp [zero_diagonal u d b i j]⟩

end Compass
