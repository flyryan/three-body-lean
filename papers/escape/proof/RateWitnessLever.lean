import RateShootFinal

/-! Choose a rotation giving the two prescribed relative velocities. Axial translation of one edge is free. -/
namespace Three.RateWitness
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid RateShoot ExitPlane ImpulseSieve PathForce
variable {m : Data} {q v : Point} {Q U : Triple} {s t a d : ℝ} {n : V ℝ}


def arm (v : Point) (e : Edge) : V ℝ :=
  ((pole v ⋆₃ pole v)⁻¹) • (pole v ×₃ edgeAt v e)

def base (v : Point) (a : ℝ) : Point :=
  pack (arm v .x+a • pole v) (arm v .y)

lemma side (v : Point) (e : Edge) : arm v e ⋆₃ pole v=0 := by
  rw [arm,mul_dot,cross_dot_l,mul_zero]

lemma speed_at (h : Scalene v) (e : Edge) : arm v e ×₃ pole v=edgeAt v e := by
  rw [arm,scaled_cross,cross_double,pole_perp,zero_smul,sub_zero,
    inv_smul_smul₀ (norm_positive h.open_area).ne']

lemma realization (h : Scalene v) (a : ℝ) : turns (base v a) v (pole v) := by
  have x : edgeAt v .x=edgeAt (base v a) .x ×₃ pole v := by
    rw [base,ImpulseGeometry.left,sum_cross,scaled_cross,cross_self,smul_zero,
      add_zero,speed_at h]
  have y : edgeAt v .y=edgeAt (base v a) .y ×₃ pole v := by
    rw [base,ImpulseGeometry.right,speed_at h]
  rintro (_|_|_)
  · exact x
  · exact y
  rw [at_z,at_z,sum_cross,←x,←y]

end
end Three.RateWitness
