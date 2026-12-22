import FreeImpulseEdge

/-! The physical correction and the closed expression have the same radius derivative. -/
namespace Three.FreeImpulse
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm FreeTangent ImpulseBridge Filter Topology
variable {m : Data} {σ s t : ℝ} {p z : State} {w : Point} {q v : V ℝ} {e : Edge}


def flux (m : Data) (σ : ℝ) (p : State) :=
  momentum σ (A m (top σ p)) (field m σ p)

theorem flux_rate (m : Data) (s : σ^2=1) (f : Clear p) (r : J) :
    HasDerivAt (flux m σ p) ((-2*σ*(r:ℝ)) • A m (U σ p r)) (r:ℝ) := by
  rw [FreeTangent.identity m (f.free s)]
  exact momentum_rate _ _ _ _

def both (m : Data) (p : State) (w : Point) (t : ℝ) :=
  pair m (flux m 1 p t) w - pair m (flux m (-1) p t) w

def primitive (m : Data) (p : State) (w : Point) (t : ℝ) :=
  contraction m (fun e => chain (edgeAt p.1 e) (edgeAt p.2 e) t) w

def rateVal (m : Data) (p : State) (w : Point) (t : ℝ) :=
  contraction m (fun e => (2*t) • jet (edgeAt p.1 e) (edgeAt p.2 e) t) w

theorem primitive_rate (m : Data) (f : Clear p) (w : Point) (t : ℝ) :
    HasDerivAt (primitive m p w) (rateVal m p w t) t := by
  have d (e : Edge) := (dot_right (chain_rate (velocity_ne f e) (offset_ne f e) t)
    (edgeAt w e)).const_mul (factors m e)
  exact ((d .x).add (d .y)).add (d .z)

theorem edge_U (σ : ℝ) (p : State) (t : ℝ) (e : Edge) :
    edgeAt (U σ p t) e=ImpulseIntegral.u (edgeAt p.1 e) (edgeAt p.2 e) σ t := by
  rw [U_form,edge_add,edge_smul,edge_smul]
  rfl

theorem rate_eq (m : Data) (p : State) (w : Point) (t : ℝ) :
    pair m ((-2*1*t) • A m (U 1 p t)) w -
    pair m ((-2*(-1)*t) • A m (U (-1) p t)) w = rateVal m p w t := by
  simp only [MassForm.times,MassForm.force,contraction,rateVal,edge_U,jet,mul_dot,add_dot]
  ring

theorem both_rate (m : Data) (f : Clear p) (w : Point) (r : J) :
    HasDerivAt (both m p w) (rateVal m p w r) (r:ℝ) := by
  rw [← rate_eq]
  exact (linear_rate m (flux_rate m (σ:=1) (by norm_num) f r) w).sub
    (linear_rate m (flux_rate m (σ:= -1) (by norm_num) f r) w)

theorem difference_rate (m : Data) (f : Clear p) (w : Point) (r : J) :
    HasDerivAt (both m p w - primitive m p w) 0 (r:ℝ) := by
  have d := (both_rate m f w r).sub (primitive_rate m f w r)
  rwa [sub_self] at d

end
end Three.FreeImpulse
