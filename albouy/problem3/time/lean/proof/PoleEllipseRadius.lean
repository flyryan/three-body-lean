import PoleEllipseAxes

/-! Eccentric anomaly and the strictly positive radius. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)
open Real


def R (t : ℝ) := p.a + p.c*cos t + p.b*sin t
def dR (t : ℝ) := p.b*cos t - p.c*sin t
def X (t : ℝ) := cos t • p.A + sin t • p.B + p.C
def U (t : ℝ) := (-sin t) • p.A + cos t • p.B
def D (t : ℝ) := (-cos t) • p.A + (-sin t) • p.B
def speed (w t : ℝ) := (w / p.R t) • p.U t
def date (w t : ℝ) := (p.a*t + p.c*sin t + p.b*(1-cos t))/w

theorem positive (t : ℝ) : 0 < p.R t := by
  have s : (p.c*cos t + p.b*sin t)^2 + (p.b*cos t - p.c*sin t)^2 = p.b^2+p.c^2 := by
    linear_combination (p.b^2+p.c^2) * sin_sq_add_cos_sq t
  have l : (p.c*cos t + p.b*sin t)^2 < p.a^2 := by
    linarith [p.gap,sq_nonneg (p.b*cos t - p.c*sin t)]
  unfold R
  nlinarith [p.major, sq_nonneg (p.a+p.c*cos t+p.b*sin t)]

theorem square (t : ℝ) : p.X t ⋆₃ p.X t = p.R t^2 := by
  simp only [X,R,dot_add,add_dot,mul_dot,dot_mul,p.AA,p.BB,p.CC,p.pair,p.CA,p.CB,
    dot_comm p.B p.A,dot_comm p.A p.C,dot_comm p.B p.C]
  linear_combination (p.a^2-p.b^2-p.c^2)*sin_sq_add_cos_sq t

theorem tangent (t : ℝ) : p.U t ⋆₃ p.U t = 2*p.a*p.R t - p.R t^2 := by
  simp only [U,R,dot_add,add_dot,mul_dot,dot_mul,p.AA,p.BB,p.pair,dot_comm p.B p.A]
  linear_combination p.a^2 * sin_sq_add_cos_sq t

theorem radius (t : ℝ) : len (p.X t) = p.R t := by
  rw [len,p.square,Real.sqrt_sq (p.positive t).le]

end Seed

end
end Three.PoleEllipse
