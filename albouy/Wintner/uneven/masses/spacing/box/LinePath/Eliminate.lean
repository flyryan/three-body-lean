module

public import LinePath.Samples

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

def endPair {R : Type} [Mul R] [Sub R] (p : Quad R) (q : Lin R) : R :=
  let m:=q.c1*p.c1-p.c2*q.c0
  q.c1*(q.c1*p.c0)-m*q.c0

lemma endPair_zero {p : Quad ℝ} {q : Lin ℝ} {a : ℝ}
    (x : p.atX a=0) (y : q.atX a=0) : endPair p q=0 := by
  unfold endPair
  unfold Quad.atX at x
  unfold Lin.atX at y
  dsimp only
  linear_combination q.c1^2*x-(q.c1*p.c2*a+q.c1*p.c1-p.c2*q.c0)*y

def trimPair {R : Type} [Mul R] [Sub R] (p : Cub R) (q : Quad R) : Lin R :=
  let m:=q.c2*p.c2-p.c3*q.c1
  ⟨q.c2*(q.c2*p.c0)-m*q.c0,
   q.c2*(q.c2*p.c1-p.c3*q.c0)-m*q.c1⟩

lemma trimPair_zero {p : Cub ℝ} {q : Quad ℝ} {a : ℝ}
    (x : p.atX a=0) (y : q.atX a=0) : (trimPair p q).atX a=0 := by
  unfold Lin.atX trimPair
  unfold Cub.atX at x
  unfold Quad.atX at y
  dsimp only
  linear_combination q.c2^2*x-(q.c2*p.c3*a+q.c2*p.c2-p.c3*q.c1)*y

def trimTop {R : Type} [Mul R] [Sub R] (p : Quart R) (q : Cub R) : Quad R :=
  let m:=q.c3*p.c3-p.c4*q.c2
  ⟨q.c3*(q.c3*p.c0)-m*q.c0,
   q.c3*(q.c3*p.c1-p.c4*q.c0)-m*q.c1,
   q.c3*(q.c3*p.c2-p.c4*q.c1)-m*q.c2⟩

lemma trimTop_zero {p : Quart ℝ} {q : Cub ℝ} {a : ℝ}
    (x : p.atX a=0) (y : q.atX a=0) : (trimTop p q).atX a=0 := by
  unfold Quad.atX trimTop
  unfold Quart.atX at x
  unfold Cub.atX at y
  dsimp only
  linear_combination q.c3^2*x-(q.c3*p.c4*a+q.c3*p.c3-p.c4*q.c2)*y

/-- Fraction-free elimination. A vanishing leading term cannot give a false exclusion. -/
def eliminate {R : Type} [Zero R] [Mul R] [Sub R] [Add R] (s : ℕ→R) (F G : R→R) : R :=
  let p:=readQuart s G
  let q:=readCub s F
  let r:=trimTop p q
  endPair r (trimPair q r)

theorem eliminate_zero {F G : ℝ→ℝ} {a : ℝ} (hf : OnLine 3 F) (hg : OnLine 4 G)
    (ha : a≠0) (h : F a=0) (j : G a=0) : eliminate embed F G=0 := by
  have s := readCub_eval hf ha
  have t := readQuart_eval hg ha
  rw [h,mul_zero] at s
  rw [j,mul_zero] at t
  have u:=trimTop_zero t s
  exact endPair_zero u (trimPair_zero s u)

end LinePath
