import ApsisEnergyPotential

/-! Total energy fixes the specific Kepler energy. Angular momentum fixes the normal and the size of the eccentricity vector. -/
namespace Three.ApsisEnergy
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Ruler Axial LineShape
variable {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


def specific (m : Data) (t h : ℝ) := (2*m.mass*h)/Ruler.weight m t

theorem reading (u : r∈m.shell h ℓ) (a : Alike m r t) :
    LineKepler.energy (μ m t) r=specific m t h := by
  have j : Ruler.weight m t*(x r.2.pair ⋆₃ x r.2.pair)=2*m.mass*m.kinetic r.2 :=
    Ruler.kinetic m u.1.2.2 a.vel
  have d := weighted (a.central u.1)
  have z : m.kinetic r.2-m.potential r.1=h := u.2.1
  rw [potential a] at z
  rw [specific,eq_div_iff (weight_pos _ _).ne',LineKepler.energy,Hodograph.energy,←z]
  simp only [div_eq_mul_inv]
  linear_combination j-2*(LineKepler.radius r)⁻¹*d

lemma normal (r : Snapshot) (k : ℝ) :
    LineKepler.moment r ⋆₃ LineKepler.eccentric k r = 0 := by
  rw [LineKepler.eccentric,Hodograph.eccentric,dot_sub,dot_mul,dot_comm,cross_dot_r,
    LineKepler.bearing,dot_mul,LineKepler.moment,cross_dot_l]
  ring

lemma norm (a : m.Valid r) (k : ℝ) :
    LineKepler.eccentric k r ⋆₃ LineKepler.eccentric k r =
      k^2+LineKepler.energy k r*(LineKepler.moment r ⋆₃ LineKepler.moment r) := by
  have p : (x r.2.pair ×₃ LineKepler.moment r) ⋆₃ LineKepler.bearing r =
      (LineKepler.radius r)⁻¹*(LineKepler.moment r ⋆₃ LineKepler.moment r) := by
    rw [LineKepler.bearing,dot_mul,cycle_dot,cycle_dot]
    rfl
  have g : LineKepler.moment r ⋆₃ x r.2.pair=0 := cross_dot_r _ _
  rw [LineKepler.eccentric,Hodograph.eccentric,sub_dot,dot_sub,dot_sub,Jacobi.lagrange,
    g,mul_zero,dot_mul,p,mul_dot,dot_comm (LineKepler.bearing r),p,mul_dot,dot_mul,
    LineKepler.norm a,LineKepler.energy,Hodograph.energy,div_eq_mul_inv]
  ring

end
end Three.ApsisEnergy
