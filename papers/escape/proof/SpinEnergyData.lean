import FieldEnergyFinal

/-! Energy times squared angular momentum is invariant under Newtonian similarity. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


def L (m : Data) (p : State) := m.angular (m.body p.1) (m.body p.2)
def J (m : Data) (p : State) := L m p ⋆₃ L m p

def momentum (m : Data) (r : Snapshot) :=
  m.angular r.1 r.2 ⋆₃ m.angular r.1 r.2

def profile (m : Data) (p : State) (x : ℝ) :=
  x * (x + ScaleFamily.potential m p) * J m p / ScaleFamily.kinetic m p

theorem invariant (m : Data) (r : Snapshot) (a : 0 < d) :
    m.energy (KeplerScale.change d r).1 (KeplerScale.change d r).2 *
      momentum m (KeplerScale.change d r) = m.energy r.1 r.2 * momentum m r := by
  rw [KeplerScale.energy m a,momentum,momentum,KeplerScale.angular m a,mul_dot,dot_mul]
  field_simp

theorem scaled (e : ImpulseBridge.Eligible m p) (g : FixedEnergy.feasible m p h d) :
    momentum m (FixedEnergy.start m p h d) =
    d*(h*d+ScaleFamily.potential m p)*J m p/ScaleFamily.kinetic m p := by
  have t := (ScaleFamily.positive e).1
  have a := g.1
  have b : 0 ≤ (h*d + ScaleFamily.potential m p)/ScaleFamily.kinetic m p :=
    div_nonneg (by linarith [g.2]) t.le
  rw [momentum,FixedEnergy.spin,mul_dot,dot_mul,←mul_assoc,←pow_two,mul_pow,
    FixedEnergy.speed,mul_pow,inv_pow,Real.sq_sqrt a.le,ScaleFamily.factor,Real.sq_sqrt b]
  unfold J L
  field_simp

theorem identify (e : ImpulseBridge.Eligible m p) (g : FixedEnergy.feasible m p h d) :
    h*momentum m (FixedEnergy.start m p h d) = profile m p (h*d) := by
  rw [scaled e g,profile]
  ring

end
end Three.SpinEnergy
