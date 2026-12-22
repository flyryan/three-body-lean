import ImpulseSieveFinal

/-! Scalar invariants of one shifted edge, with the offset sign retained. -/
namespace Three.ImpulseSpan
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge ImpulseSieve
variable {q v : Point} {e f : Edge} {m : Data} {u : ℝ}

/-- The signed numerator before division by the projected acceleration. -/
def skew (q v : Point) (e : Edge) := (pole v ×₃ edgeAt v e) ⋆₃ edgeAt q e

def load (m : Data) (v : Point) (e : Edge) := torque m v e * norm2 (pole v)

lemma form (v q : Point) (m : Data) (e : Edge) (h : pole v ≠ 0) :
    D (PathForce.A m) e (q,v) =
      (torque m v e / speed v e) • (pole v ×₃ edgeAt v e) := by
  let Y := D (PathForce.A m) e (q,v)
  let x := edgeAt v e
  have a : x ×₃ Y = torque m v e • pole v := by
    simp only [x,Y,D,normal,cross_diff,cross_scaled,cross_self,smul_zero,sub_zero,relative_torque]
  have t : x ⋆₃ Y = 0 := ImpulseGeometry.transverse (velocity_edges h e) _
  have b : ((x ×₃ Y) ×₃ x) = (torque m v e • pole v) ×₃ x := by rw [a]
  rw [cross_double,t,zero_smul,sub_zero,scaled_cross] at b
  change Y = (torque m v e / (x ⋆₃ x)) • (pole v ×₃ x)
  rw [div_eq_mul_inv,mul_comm,mul_smul,←b,inv_smul_smul₀ (self_ne (velocity_edges h e))]

lemma proj_norm (v q : Point) (m : Data) (e : Edge) (h : pole v ≠ 0) :
    let R := D (PathForce.A m) e (q,v)
    R ⋆₃ R = (torque m v e)^2 * norm2 (pole v) / speed v e := by
  have i : speed v e ≠ 0 := self_ne (velocity_edges h e)
  dsimp only
  rw [form v q m e h,mul_dot,dot_mul,cross_sq,pole_perp,zero_pow (by decide),sub_zero]
  change (torque m v e / speed v e) * (torque m v e / speed v e *
    (norm2 (pole v) * speed v e)) = _
  field_simp

lemma offset (h : pole v ≠ 0) (g : torque m v e ≠ 0) (q : Point) :
    shift (PathForce.A m) e (q,v) = skew q v e / load m v e := by
  have hn : norm2 (pole v) ≠ 0 := self_ne h
  have i : speed v e ≠ 0 := self_ne (velocity_edges h e)
  rw [shift,proj_norm v q m e h,form v q m e h,dot_mul]
  have t : B e (q,v) ⋆₃ (pole v ×₃ edgeAt v e) = skew q v e :=
    project_dot (cross_dot_r _ _) _
  rw [t,load]
  field_simp

end
end Three.ImpulseSpan
