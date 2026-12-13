module

public import ThreeBody.FocusLinear
public import ThreeBody.PowerTrack

/-! # An ordered flat release in units of the initial close gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

/-- The scale convention is on the left pair. Both endpoints are free
of collisions. The last point is the limiting first alignment. -/
structure EndFall (M : Masses) (h T : ℝ) (P : Cut.Track) : Prop extends Focus M h T P where
  rp : ∀ t ∈ Icc 0 T, 0 < P.r t
  freq : ∀ t ∈ Icc 0 T, P.rate t = (P.r t * √(P.r t))⁻¹
  dr : ∀ t ∈ Icc 0 T, HasDerivAt P.r (-P.v t / √(P.r t)) t
  dv : ∀ t ∈ Icc 0 T, HasDerivAt P.v (P.rate t * (g M (P.x t) - P.v t ^ 2/2)) t
  unit : P.r 0 * P.x 0 = 1

def pairGM (M : Masses) := M.G * (M.m₁ + M.m₂)
def thirdGM (M : Masses) := M.G * M.m₃
def share (M : Masses) := M.m₂ / (M.m₁ + M.m₂)
def weight (M : Masses) := M.m₃ * (M.m₁ + M.m₂)
def reduced (M : Masses) := M.m₁ * M.m₂ * M.total / (M.m₃ * (M.m₁ + M.m₂)^2)

lemma pairGM_pos (M : Masses) : 0 < pairGM M := mul_pos M.grav (add_pos M.h₁ M.h₂)
lemma thirdGM_pos (M : Masses) : 0 < thirdGM M := mul_pos M.grav M.h₃
lemma weight_pos (M : Masses) : 0 < weight M := mul_pos M.h₃ (add_pos M.h₁ M.h₂)
lemma reduced_pos (M : Masses) : 0 < reduced M := by
  unfold reduced
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.total_pos
  positivity

/-- Dividing both Jacobi lengths by the span gives x and arm. -/
def arm (M : Masses) (x : ℝ) := 1 - share M * x
def lever (M : Masses) (x : ℝ) := x * arm M x
def slope (M : Masses) (x : ℝ) := 1 - 2 * share M * x

lemma arm_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < arm M x := by
  have h := add_pos M.h₁ M.h₂
  have hs : share M < 1 := (div_lt_one h).mpr (lt_add_of_pos_left _ M.h₁)
  exact sub_pos.mpr ((mul_lt_of_lt_one_left hx.1 hs).trans hx.2)

lemma lever_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < lever M x :=
  mul_pos hx.1 (arm_pos M hx)

lemma inertia (M : Masses) (x : ℝ) :
    J M x = weight M * (arm M x ^ 2 + reduced M * x ^ 2) := by
  have h := add_pos M.h₁ M.h₂
  have := M.h₃
  unfold J weight arm share reduced Masses.total
  field_simp
  ring

/-- Coefficients with removable singularities cancelled. Here y is
the ratio of the current span to the span at release. -/
def pull (M : Masses) (x : ℝ) :=
  pairGM M - thirdGM M * x^2 * (1/(1-x)^2 - 1)
def torque (M : Masses) (x y : ℝ) :=
  thirdGM M * arm M x * (x^2 - 3*x + 3) / ((1-x)^3 * y^3)
def recoil (M : Masses) (x y d : ℝ) :=
  reduced M * d^2 / (arm M x ^ 2 * y^2)

lemma torque_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) (hy : 0 < y) :
    0 < torque M x y := by
  have h : 0 < x^2 - 3*x + 3 := by nlinarith [sq_nonneg (2*x-3)]
  exact div_pos (mul_pos (mul_pos (thirdGM_pos M) (arm_pos M hx)) h)
    (mul_pos (pow_pos (sub_pos.mpr hx.2) _) (pow_pos hy _))

lemma recoil_nonneg (M : Masses) (x y d : ℝ) : 0 ≤ recoil M x y d :=
  div_nonneg (mul_nonneg (reduced_pos M).le (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

def gap (P : Cut.Track) (t : ℝ) := P.r t * P.x t
def inward (P : Cut.Track) (t : ℝ) := (P.x t * P.v t - P.p t) / √(P.r t)
def normalized (P : Cut.Track) (t : ℝ) := P.x 0 * P.r t
def tilt (M : Masses) (P : Cut.Track) (Y : ℝ → ℝ) (t : ℝ) :=
  lever M (P.x 0) * Y t / lever M (P.x t)
def moment (M : Masses) (P : Cut.Track) (Y Z : ℝ → ℝ) (t : ℝ) :=
  lever M (P.x t) * Z t + slope M (P.x t) * P.p t * Y t
def impulse (M : Masses) (P : Cut.Track) (Y Z : ℝ → ℝ) (t : ℝ) :=
  √(P.r t) * moment M P Y Z t / J M (P.x t) *
    (weight M * lever M (P.x 0) / P.x 0 ^ 3)

def pair (M : Masses) (P : Cut.Track) (T : ℝ) (Y Z : ℝ → ℝ) : Power.Track where
  ε := P.x 0
  T := T
  a := gap P
  u := inward P
  θ := tilt M P Y
  W := impulse M P Y Z
  f := fun t => pull M (P.x t)
  g := fun t => torque M (P.x t) (normalized P t)
  j := fun t => recoil M (P.x t) (normalized P t) (P.x 0)

end ThreeBody.Release.EndGap
