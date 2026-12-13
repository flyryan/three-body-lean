module

public import ThreeBody.ShapeLaunch
public import ThreeBody.ExactSign
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exact, finite input data in any Euclidean dimension -/
@[expose] public section
open scoped RealInnerProductSpace
namespace ThreeBody.Exact

/-- Positive rational masses and gravity. No units or normalization assumed. -/
structure Parameters where
  a : ℚ
  b : ℚ
  c : ℚ
  g : ℚ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hg : 0 < g

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Triple (n : ℕ) := Vec n × Vec n × Vec n
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def dot (x y : Vec n) := ∑ i, x i * y i
def l (Q : Triple n) : Vec n := Q.2.1-Q.1
def r (Q : Triple n) : Vec n := Q.2.2-Q.2.1
def f (Q : Triple n) : Vec n := Q.2.2-Q.1

noncomputable def point (x : Vec n) : Space n := WithLp.toLp 2 (fun i => (x i:ℝ))
noncomputable def embed (Q : Triple n) : Bodies (Space n) :=
  (point Q.1,point Q.2.1,point Q.2.2)

lemma sub_cast (x y : Vec n) : point (x-y) = point x-point y := by
  ext i
  simp [point]

lemma dot_cast (x y : Vec n) : (dot x y:ℝ) = ⟪point x,point y⟫ := by
  simp only [dot,point,PiLp.inner_apply,Real.inner_apply]
  push_cast
  rfl

lemma sq_cast (x : Vec n) : (dot x x:ℝ) = ‖point x‖^2 := by
  rw [dot_cast,real_inner_self_eq_norm_sq]

def x (Q : Triple n) := dot (l Q) (l Q)
def y (Q : Triple n) := dot (r Q) (r Q)
def z (Q : Triple n) := dot (f Q) (f Q)
def det (Q : Triple n) := x Q * y Q - dot (l Q) (r Q)^2
def regular (Q : Triple n) := decide (0 < det Q)
def equalSides (Q : Triple n) := decide (x Q = y Q ∧ y Q = z Q)

lemma x_cast (Q : Triple n) : (x Q:ℝ) = Uniform.d12 (embed Q) := by
  rw [x,sq_cast,l,sub_cast]; rfl
lemma y_cast (Q : Triple n) : (y Q:ℝ) = Uniform.d23 (embed Q) := by
  rw [y,sq_cast,r,sub_cast]; rfl
lemma z_cast (Q : Triple n) : (z Q:ℝ) = Uniform.d13 (embed Q) := by
  rw [z,sq_cast,f,sub_cast]; rfl

lemma det_cast (Q : Triple n) : (det Q:ℝ) = (Round.sides (embed Q)).det := by
  unfold det
  push_cast
  rw [x_cast,y_cast,dot_cast,l,r,sub_cast,sub_cast]
  rfl

theorem regular_iff (Q : Triple n) : regular Q = true ↔ triangle (embed Q) := by
  rw [regular,decide_eq_true_eq]
  change 0 < det Q ↔ 0 < (Round.sides (embed Q)).det
  rw [← det_cast]
  norm_cast

theorem equilateral_iff (Q : Triple n) :
    equalSides Q = true ↔ Uniform.equilateral (embed Q) := by
  rw [equalSides,decide_eq_true_eq,Uniform.equilateral,← x_cast,← y_cast,← z_cast]
  norm_cast

namespace Parameters
variable (p : Parameters)

noncomputable def real : Masses :=
  ⟨p.a,p.b,p.c,p.g,by exact_mod_cast p.ha,by exact_mod_cast p.hb,
    by exact_mod_cast p.hc,by exact_mod_cast p.hg⟩

def total := p.a+p.b+p.c
def ab := p.a*p.b/p.total
def bc := p.b*p.c/p.total
def ac := p.a*p.c/p.total
def weight := p.ab+p.bc+p.ac
def light := min p.ab (min p.bc p.ac)
def factor := p.a*p.b*p.c/p.total
def gravity := p.g*p.total

lemma total_cast : (p.total:ℝ) = p.real.total := by simp [total,real,Masses.total]
lemma ab_cast : (p.ab:ℝ) = p.real.m₁*p.real.m₂/p.real.total := by
  simp [ab,p.total_cast,real]
lemma bc_cast : (p.bc:ℝ) = p.real.m₂*p.real.m₃/p.real.total := by
  simp [bc,p.total_cast,real]
lemma ac_cast : (p.ac:ℝ) = p.real.m₁*p.real.m₃/p.real.total := by
  simp [ac,p.total_cast,real]
lemma weight_cast : (p.weight:ℝ) = Sundman.weight p.real := by
  simp [weight,p.ab_cast,p.bc_cast,p.ac_cast,Sundman.weight]
lemma light_cast : (p.light:ℝ) = p.real.light := by
  simp [light,p.ab_cast,p.bc_cast,p.ac_cast,Masses.light]
lemma factor_cast : (p.factor:ℝ) = p.real.factor := by
  simp [factor,p.total_cast,real,Masses.factor]
lemma gravity_cast : (p.gravity:ℝ) = p.real.G*p.real.total := by
  simp [gravity,p.total_cast,real]

end Parameters
end ThreeBody.Exact
