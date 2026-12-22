import ApsisCircleFinal

/-! The gravitational coefficient of the Euler shape is its effective inverse-square constant times the reduced inertia. -/
namespace Three.ApsisEnergy
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Ruler Axial LineShape
variable {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


def strength (m : Data) (t : ℝ) :=
  m.m₁*m.m₂ + m.m₂*m.m₃/|t| + m.m₁*m.m₃/|1+t|

lemma abs_factor (x : ℝ) (u : x≠0) : x*unitForce x=1/|x| := by
  have a := abs_ne_zero.mpr u
  rw [unitForce]
  field_simp
  nlinarith [sq_abs x]

lemma weighted (a : central m t) :
    Ruler.weight m t*μ m t = m.mass*(m.G*strength m t) := by
  have f : -(Ruler.weight m t*leftForce m t)
      = m.mass*(m.m₁*m.m₂+m.m₂*m.m₃*(t*unitForce t)+m.m₁*m.m₃*((1+t)*unitForce (1+t))) := by
    have d := a.2.2
    unfold Ruler.weight leftForce Data.mass
    unfold rightForce leftForce at d
    linear_combination (m.m₂*m.m₃*t+m.m₁*m.m₃*(1+t))*d
  rw [abs_factor t a.1,abs_factor (1+t) a.2.1] at f
  rw [μ,strength]
  simp only [div_eq_mul_inv] at f ⊢
  linear_combination m.G*f

lemma potential (a : Alike m r t) :
    m.potential r.1=m.G*strength m t/LineKepler.radius r := by
  have y : r.1.c-r.1.b=t • (r.1.b-r.1.a) := a.pos
  rw [Data.potential,other a.pos,y,stretch,stretch,strength]
  change _ = _ /len (r.1.b-r.1.a)
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end Three.ApsisEnergy
