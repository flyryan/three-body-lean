import PoleChartData

/-! The outgoing square root and the nonzero variation of the outer speed. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


/-- Scaled displacements to the exterior mass. The multipliers are β and −α. -/
def leg (b : ℝ) (w : Space) := p.n w.2 + (w.1*b) • w.2.1
def U (w : Space) := p.m.G*p.m.m₃*
    (p.m.m₁ / len (p.leg p.β w) + p.m.m₂ / len (p.leg (-p.α) w))
def speedSq (w : Space) :=
  (2*(p.h - p.e w.2 + w.1*p.U w)/p.ν - w.1^2*(p.tangent w.2 ⋆₃ p.tangent w.2))/p.N w.2
def a (w : Space) := Real.sqrt (p.speedSq w)
def A (z : State) := p.a (0,z)
def ρ (z : State) := (p.A z)⁻¹
def j (z : State) := p.U (0,z) / (p.ν * p.N z * p.A z)
def Y (w : Space) := w.1⁻¹ • p.n w.2
def Vout (w : Space) := p.a w • p.n w.2 + w.1 • p.tangent w.2

lemma leg0 (b : ℝ) (z : State) : p.leg b (0,z) = p.n z := by simp [leg]
lemma speed0 (z : State) :
    p.speedSq (0,z) = 2*(p.h - p.e z)/p.ν / p.N z := by simp [speedSq]

variable {p} {z : State}
theorem speedPos (k : z ∈ p.O) : 0 < p.speedSq (0,z) := by
  rw [speed0]
  exact div_pos (div_pos (mul_pos two_pos (sub_pos.mpr k.2.2.2)) p.ν_pos) (N_pos k)
theorem positive (k : z ∈ p.O) : 0 < p.A z := Real.sqrt_pos.2 (speedPos k)
theorem bindingPos (k : z ∈ p.O) : 0 < p.U (0,z) := by
  rw [U,leg0,leg0]
  exact mul_pos (mul_pos p.m.hG p.m.h₃) (add_pos
    (div_pos p.m.h₁ (length_pos k.2.1)) (div_pos p.m.h₂ (length_pos k.2.1)))

theorem effect (k : z ∈ p.O) : 0 < p.j z :=
  div_pos (bindingPos k) (mul_pos (mul_pos p.ν_pos (N_pos k)) (positive k))

end Site

end
end Three.PoleChart
