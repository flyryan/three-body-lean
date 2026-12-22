import ScaleRayTriple

/-! Quadratic energy correction for any ordinary target, even a stationary one. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {m : Data} {p v : Triple} {r : Snapshot} {a b t : ℝ}

def moment (m : Data) (p v : Triple) :=
  m.m₁*(p.a ⋆₃ v.a) + m.m₂*(p.b ⋆₃ v.b) + m.m₃*(p.c ⋆₃ v.c)

theorem kin_add (m : Data) (t : ℝ) (p v : Triple) :
    m.kinetic (radial t p v) = m.kinetic v + t * moment m p v + t^2 * m.kinetic p := by
  simp only [Data.kinetic,radial,moment,add_dot,dot_add,mul_dot,dot_mul,
    dot_comm v.a p.a,dot_comm v.b p.b,dot_comm v.c p.c]
  ring

theorem kin_pos (m : Data) (p : Triple) (d : p.pair ≠ 0) : 0 < m.kinetic p := by
  have a := mul_nonneg m.h₁.le (RealPhase.sq_nonneg p.a)
  have b := mul_nonneg m.h₂.le (RealPhase.sq_nonneg p.b)
  have c := mul_nonneg m.h₃.le (RealPhase.sq_nonneg p.c)
  unfold Data.kinetic
  apply mul_pos (by norm_num)
  by_contra! h
  have e (k : ℝ) (g : 0 < k) (x : V ℝ) (y : k * (x ⋆₃ x) ≤ 0) : x = 0 := by
    by_contra n
    exact (mul_pos g (norm_positive n)).not_ge y
  apply d
  rw [Triple.pair,e _ m.h₁ p.a (by linarith),e _ m.h₂ p.b (by linarith),
    e _ m.h₃ p.c (by linarith),sub_zero]
  funext i
  cases i <;> rfl

theorem kin_apart (m : Data) (h : p.apart) : 0 < m.kinetic p := by
  apply kin_pos
  intro l
  have e := p.ex
  rw [l] at e
  have b : edgeAt (0:Point) .x = 0 := by funext i; rw [at_x]; rfl
  rw [b] at e
  exact h.1 (sub_eq_zero.mp e.symm).symm

/-- Two distinct radial velocities whenever the required kinetic budget
is greater than the value at zero adjustment. -/
theorem two_real (a : ℝ) (h : 0 < b) :
    ∃ t r : ℝ, t ≠ r ∧ t^2 = a*t+b ∧ r^2 = a*r+b := by
  have c : 0 < a^2+4*b := by positivity
  have d := Real.sq_sqrt c.le
  have g := Real.sqrt_pos.mpr c
  refine ⟨(a+Real.sqrt (a^2+4*b))/2,(a-Real.sqrt (a^2+4*b))/2,?_,?_,?_⟩
  · linarith
  · linear_combination d/4
  · linear_combination d/4

end
end Three.ScaleRay
