module

public import LineArea.Screen

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! Inverting the central force matrix with the sites held fixed.
The two free scalars are the first acceleration and the central
multiplier. Neither the masses nor the multiplier are divided out. -/

abbrev List4 (R : Type) := Label → R

section
variable {R : Type} [Field R] (a : Edges R)

def skew (m : List4 R) : List4 R :=
  ![a.P*m 1+a.Q*m 2+a.R'*m 3,
    -a.P*m 0+a.S*m 2+a.T*m 3,
    -a.Q*m 0-a.S*m 1+a.U*m 3,
    -a.R'*m 0-a.T*m 1-a.U*m 2]

def solve (b : List4 R) : List4 R :=
  ![(-a.U*b 1+a.T*b 2-a.S*b 3)/a.pf,
    (a.U*b 0-a.R'*b 2+a.Q*b 3)/a.pf,
    (-a.T*b 0+a.R'*b 1-a.P*b 3)/a.pf,
    (a.S*b 0-a.Q*b 1+a.P*b 2)/a.pf]

lemma right (h : a.pf ≠ 0) (b : List4 R) : skew a (solve a b) = b := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [solve,skew,Matrix.cons_val] <;> field_simp <;> unfold Edges.pf <;> ring

lemma left (h : a.pf ≠ 0) (m : List4 R) : solve a (skew a m) = m := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [solve,skew,Matrix.cons_val] <;> field_simp <;> unfold Edges.pf <;> ring

lemma skew_linear (m n : List4 R) (r s : R) :
    skew a (fun i=>r*m i+s*n i) = fun i=>r*skew a m i+s*skew a n i := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> simp only [skew,Matrix.cons_val] <;> ring

end

structure Frame where
  u : ℝ
  v : ℝ
  first : 2 < u
  last : u < v

namespace Frame
variable (F : Frame)

def X := sites F.u F.v
def gaps := Edges.form F.u F.v
def B := solve F.gaps (fun _=>1)
def C := solve F.gaps (fun i=> -F.X i)

lemma pf : F.gaps.pf ≠ 0 := (Centrality.regular F.first F.last).2

lemma row (m : List4 ℝ) : skew F.gaps m = LineGuard.pull F.u F.v m := by
  obtain ⟨a,b,c,d⟩:=pull_rows m F.first F.last
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [skew,gaps,Edges.form,Matrix.cons_val,a,b,c,d] <;> ring

lemma central (r s : ℝ) :
    Balanced (fun i=>r*F.B i+s*F.C i) F.u F.v s := by
  intro i
  rw [← F.row, skew_linear,B,C,right _ F.pf,right _ F.pf]
  simp only [X,show sites F.u F.v 0=0 from rfl]
  ring

lemma recover {m : List4 ℝ} {l : ℝ} (h : Balanced m F.u F.v l) :
    ∃ w, m = fun i=>w*F.B i+l*F.C i := by
  refine ⟨LineGuard.pull F.u F.v m 0,?_⟩
  apply (show Function.Injective (skew F.gaps) from
    Function.LeftInverse.injective (f:=skew F.gaps) (g:=solve F.gaps) (left F.gaps F.pf))
  rw [skew_linear,B,C,right _ F.pf,right _ F.pf,F.row]
  funext i
  unfold X
  linear_combination h i

end Frame

end

end LineChart
