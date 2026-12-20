import PoleClockFinal
import Exterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A complete nonradial Kepler ellipse in a three-dimensional real plane. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology


/-- The square root of the dot product is the Euclidean length, distinct from the
    sup norm used by the ambient topology on a Cartesian triple. -/
def len (x : V ℝ) := Real.sqrt (x ⋆₃ x)

lemma sq_nonnegative (x : V ℝ) : 0 ≤ x ⋆₃ x := by
  simp only [dot3, ← sq]
  positivity
lemma sq_positive {x : V ℝ} (h : x ≠ 0) : 0 < x ⋆₃ x := by
  contrapose! h
  unfold dot3 at h
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
lemma len_sq (x : V ℝ) : x ⋆₃ x = len x ^ 2 := (Real.sq_sqrt (sq_nonnegative x)).symm
lemma length_pos {x : V ℝ} (h : x ≠ 0) : 0 < len x := Real.sqrt_pos.2 (sq_positive h)

def specific (κ : ℝ) (x v : V ℝ) : ℝ := v ⋆₃ v / 2 - κ / len x

/-- Initial velocity in units of the square root of minus twice the specific energy. -/
structure Seed where
  x : V ℝ
  u : V ℝ
  a : ℝ
  r : ℝ
  major : 0 < a
  dist : 0 < r
  size : x ⋆₃ x = r ^ 2
  vis : u ⋆₃ u = 2*a/r-1
  spin : x ×₃ u ≠ 0

namespace Seed
variable (p : Seed)

def b := p.x ⋆₃ p.u
def c := p.r-p.a
def A := (p.a/p.r) • p.x - p.b • p.u
def B := p.r • p.u
def C := p.x-p.A

lemma offset : p.a • p.C = p.c • p.A + p.b • p.B := by
  have hr := p.dist.ne'
  funext i
  simp only [C,c,A,B, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

lemma gap : p.b^2 + p.c^2 < p.a^2 := by
  have h := sq_positive p.spin
  rw [cross_sq,p.size,p.vis] at h
  have e : p.r^2*(2*p.a/p.r-1) = p.a^2-p.c^2 := by
    have hr := p.dist.ne'
    unfold c
    field_simp
    ring
  rw [e] at h
  unfold b
  linarith

lemma AB : p.A ×₃ p.B = p.a • (p.x ×₃ p.u) := by
  have hr := p.dist.ne'
  funext i
  fin_cases i <;> simp [A,B,cross] <;> field_simp <;> ring

end Seed

end
end Three.PoleEllipse
