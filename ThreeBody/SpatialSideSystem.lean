module

public import ThreeBody.SpatialSideCancel

/-! # Scalar equations for three cyclically oriented sides of a moving triangle -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

/-- For one directed edge U these are U·U, U·U' and U'·U'. -/
structure Row where
  s : Trace
  h : Trace
  v : Trace

/-- The three edges are B−A, C−B, A−C, in that order.
The signed entry is U·V'−U'·V for any two consecutive edges. -/
structure Shape where
  a : Row
  b : Row
  c : Row
  d : Trace

/-- U·V and its derivative, for consecutive edges U,V,W with sum zero. -/
def mid (x y z : Row) (t : ℝ) := (1/2:ℝ)*(z.s t-x.s t-y.s t)
def changeMid (x y z : Row) (t : ℝ) := z.h t-x.h t-y.h t

/-- T is G times the total mass. i is G times the mass opposite edge U.
Then U'' = along U + across V, where the two coefficients are scalar. -/
def along (T i : ℝ) (x z : Row) (t : ℝ) :=
  (-T)*factor x.s t + i*(factor x.s t-factor z.s t)
def across (i : ℝ) (y z : Row) (t : ℝ) :=
  i*(factor y.s t-factor z.s t)

def force (T i : ℝ) (x y z : Row) (t : ℝ) :=
  along T i x z t*x.s t + across i y z t*mid x y z t

def work (T i : ℝ) (x y z : Row) (t : ℝ) :=
  2*along T i x z t*x.h t + across i y z t*changeMid x y z t

def twist (T i j : ℝ) (x y z : Row) (t : ℝ) :=
  (along T j y x t - along T i x z t)*mid x y z t +
    across j z x t * mid z x y t - across i y z t*y.s t

structure Law (T i : ℝ) (d : Trace) (x y z : Row) : Prop where
  mass : 0 < i
  pos : 0 < x.s 0
  size : Rate x.s (fun t => 2*x.h t)
  slope : Rate x.h (fun t => x.v t+force T i x y z t)
  speed : Rate x.v (fun t => work T i x y z t-across i y z t*d t)

structure Dynamics (T i j k : ℝ) (p : Shape) : Prop where
  first : Law T i p.d p.a p.b p.c
  second : Law T j p.d p.b p.c p.a
  third : Law T k p.d p.c p.a p.b
  last : Rate p.d (twist T i j p.a p.b p.c)

structure Close (n : ℕ) (x y : Row) : Prop where
  s : Same n x.s y.s
  h : Same n x.h y.h
  v : Same n x.v y.v

structure Three (n : ℕ) (p q : Shape) : Prop where
  a : Same n p.a.s q.a.s
  b : Same n p.b.s q.b.s
  c : Same n p.c.s q.c.s

structure Rows (n : ℕ) (p q : Shape) : Prop where
  a : Close n p.a q.a
  b : Close n p.b q.b
  c : Close n p.c q.c

/-- The three derivatives of an edge row at the observation time. -/
theorem Law.initial {T i : ℝ} {d : Trace} {x y z : Row} (h : Law T i d x y z) :
    deriv x.s 0 = 2*x.h 0 ∧
    deriv x.h 0 = x.v 0+force T i x y z 0 ∧
    deriv x.v 0 = work T i x y z 0-across i y z 0*d 0 :=
  ⟨h.size.self_of_nhds.deriv,h.slope.self_of_nhds.deriv,h.speed.self_of_nhds.deriv⟩

end ThreeBody.Space.Sides
