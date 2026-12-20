import PoleChartOperations

/-! Outer angular momentum, an unnormalized ray and its transverse velocity. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse


/-- One prescribed energy and angular momentum vector. -/
structure Site where
  m : RealPhase.Data
  h : ℝ
  L : V ℝ

abbrev Space := ℝ × State

namespace Site
variable (p : Site)

def M := p.m.m₁+p.m.m₂
def μ := p.m.m₁*p.m.m₂/p.M
def ν := p.M*p.m.m₃/(p.M+p.m.m₃)
def α := p.m.m₁/p.M
def β := p.m.m₂/p.M
def κ := p.m.G*p.M
def e (z : State) := p.μ*energy p.κ z
def C (z : State) := p.L - p.μ • biv z
def n (z : State) := p.C z ×₃ z.2.2
def N (z : State) := p.n z ⋆₃ p.n z
def tangent (z : State) := (p.ν*p.N z)⁻¹ • (p.C z ×₃ p.n z)

def O : Set State :=
  {z | biv z ≠ 0 ∧ p.n z ≠ 0 ∧ p.e z < 0 ∧ p.e z < p.h}

theorem M_pos : 0 < p.M := add_pos p.m.h₁ p.m.h₂
theorem μ_pos : 0 < p.μ := div_pos (mul_pos p.m.h₁ p.m.h₂) p.M_pos
theorem ν_pos : 0 < p.ν :=
  div_pos (mul_pos p.M_pos p.m.h₃) (add_pos p.M_pos p.m.h₃)
theorem κ_pos : 0 < p.κ := mul_pos p.m.hG p.M_pos
theorem shares : p.α + p.β = 1 := by
  rw [α,β,←add_div]
  exact div_self p.M_pos.ne'

variable {p} {z : State}
lemma valid (k : z ∈ p.O) : z.1 ≠ 0 := fun h => k.1 (by rw [biv,h,zero_cross])
lemma transverse (k : z ∈ p.O) : p.C z ≠ 0 := fun h => k.2.1 (by rw [n,h,zero_cross])
lemma N_pos (k : z ∈ p.O) : 0 < p.N z := sq_positive k.2.1
lemma perpendicular (p : Site) (z : State) : p.n z ⋆₃ p.tangent z = 0 := by
  rw [tangent,dot_mul,dot_comm,cross_dot_r,mul_zero]

end Site

end
end Three.PoleChart
