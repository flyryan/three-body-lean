module

public import Compass.Metric

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
abbrev Table (K : Type) := Label → Label → K
abbrev Square (K : Type) := Matrix Idx Idx K

/-- Gram matrix of the three differences from velocity 0, by polarization. -/
def gram {K : Type} [Field K] (D : Table K) : Square K :=
  Matrix.of fun i j => (D i.succ 0+D j.succ 0-D i.succ j.succ)/2

lemma gram_dot (u : Row Label ℝ) (i j : Idx) :
    gram (edge u) i j=(u i.succ-u 0) ⬝ᵥ (u j.succ-u 0) := by
  simp only [gram,Matrix.of_apply,edge,sub_dotProduct,dotProduct_sub,
    dotProduct_comm (u j.succ) (u i.succ),dotProduct_comm (u 0) (u i.succ),
    dotProduct_comm (u 0) (u j.succ)]
  ring

lemma gram_det (u : Row Label ℝ) : (gram (edge u)).det=(base u).det^2 := by
  have q : gram (edge u)=base u*(base u)ᵀ := by
    ext i j
    rw [gram_dot]
    rfl
  rw [q,Matrix.det_mul,Matrix.det_transpose,sq]

lemma flat_gram : Flat u ↔ (gram (edge u)).det=0 := by
  rw [Horizon.flat_iff,gram_det,sq_eq_zero_iff]

/-- Testing determinant and principal minors on the real input. -/
def Fits {K : Type} [Field K] [LE K] (D : Table K) :=
  (∀ i,D i i=0) ∧ (∀ i j,D i j=D j i) ∧
  (∀ i,0≤gram D i i) ∧
  (∀ i j, gram D i j ^ 2 ≤ gram D i i * gram D j j) ∧
  (gram D).det=0

lemma minor (x y : V ℝ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  have h:=dot_nonneg (x ⨯₃ y)
  rw [cross_dot_cross,dotProduct_comm y x] at h
  nlinarith

lemma fits (f : Flat u) : Fits (edge u) := by
  refine ⟨fun i=>by rw [edge,sub_self,zero_dotProduct],?_,?_,?_,flat_gram.mp f⟩
  · intro i j
    rw [edge,edge,←len_sq,←len_sq,len_sub]
  · intro i;rw [gram_dot];exact dot_nonneg _
  intro i j
  rw [gram_dot,gram_dot,gram_dot]
  exact minor _ _

/-- Selecting rows and columns preserves singularity, even for repeated labels. -/
lemma sub_det {A : Square ℝ} (h : A.det=0) (f g : Idx → Idx) :
    (A.submatrix f g).det = 0 := by
  have z : (A.submatrix f (id : Idx → Idx)).det=0 := by
    have e := Matrix.submatrix_mul (1 : Square ℝ) A f id id Function.bijective_id
    rw [Matrix.one_mul] at e
    rw [e,Matrix.det_mul,Matrix.submatrix_id_id,h,mul_zero]
  have e := Matrix.submatrix_mul A (1 : Square ℝ) f id g Function.bijective_id
  rw [Matrix.mul_one] at e
  rw [e,Matrix.det_mul,z,zero_mul]

end Compass
