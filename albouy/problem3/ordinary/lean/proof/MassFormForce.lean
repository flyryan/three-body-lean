import MassFormMetric

/-! Pairing the unit-force vector with any variation removes the mass matrix. -/
namespace Three.MassForm
noncomputable section
open RealPhase PathForce ImpulseBridge Filter Topology
variable {m : Data} {x y q v w : Point} {p z : State} {r t : ℝ}


open ImpulseIntegral

def contraction (m : Data) (f : Edge → V ℝ) (w : Point) :=
  factors m .x * (f .x ⋆₃ edgeAt w .x) + factors m .y * (f .y ⋆₃ edgeAt w .y) +
  factors m .z * (f .z ⋆₃ edgeAt w .z)

theorem force (m : Data) (q w : Point) :
    pair m (A m q) w = -contraction m (fun e => F (edgeAt q e)) w := by
  unfold pair contraction
  rw [div_eq_iff m.mass_pos.ne',at_z (A m q),at_z w,ImpulseSieve.field_left,
    ImpulseSieve.field_right]
  simp only [F,add_dot,mul_dot,dot_add,ImpulseSieve.invCube,RealPhase.dist,
    RealPhase.len,Data.mass,factors]
  ring

theorem projection_rate {f : ℝ → V ℝ} {u : V ℝ} (z : V ℝ) (d : HasDerivAt f u 0)
    (n : f 0 ≠ 0) :
    HasDerivAt (fun t => F (f t) ⋆₃ z)
      ((len (f 0))⁻¹ ^ 3 * (u ⋆₃ z) -
        3 * ((len (f 0))⁻¹ ^ 5) * (f 0 ⋆₃ u) * (f 0 ⋆₃ z)) 0 := by
  have h := (length_pos_iff _).mpr n
  have a := (ImpulseGeometry.dot_rate d d).sqrt (ImpulseGeometry.self_ne n)
  have b := ImpulseGeometry.dot_rate d (hasDerivAt_const (0:ℝ) z)
  simp only [F,mul_dot]
  convert! ((a.inv h).pow 3).mul b using 1
  rw [dot_zero,dot_comm u (f 0)]
  simp only [Pi.pow_apply,Pi.inv_apply,inv_pow]
  unfold len at h ⊢
  field_simp
  ring

def jac (m : Data) (q : Point) := fderiv ℝ (A m) q

theorem vary {f : ℝ → Point} (m : Data) (d : HasDerivAt f x 0) (n : Apart (f 0)) :
    HasDerivAt (fun t => A m (f t)) (jac m (f 0) x) 0 :=
  (PathForce.analytic m n).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d

end
end Three.MassForm
