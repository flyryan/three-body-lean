import ExitFlightFree

/-! A divided displacement with an ordinary second derivative. -/
namespace Three.ExitFlight
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def change (m : Data) (g : ℝ) (v b : Point) (H : Track) (s : ℝ) :=
  pos m g v b H (s-4) - s • v

def rate (m : Data) (g : ℝ) (v : Point) (H : Track) (s : ℝ) :=
  vel m g v H (s-4) - v

lemma correction_ode (w : Sol m 0 v q H) (g : ℝ) (b : Point) :
    ODE m g v q (change m g v b H) (rate m g v H) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
  have a := (hasDerivAt_id' s).sub_const 4
  have h : -3<s-4:=by linarith
  have f:=((first m g v b H h).scomp_of_eq s a rfl).sub ((hasDerivAt_id' s).smul_const v)
  have t:=((free_rate w g h).scomp_of_eq s a rfl).sub_const v
  rw [one_smul,one_smul] at f
  rw [one_smul,sub_add_cancel] at t
  exact ⟨f,t⟩

lemma factor (m : Data) (g : ℝ) (v b q : Point) (H : Track) (s t : ℝ) :
    pos m (g*t) v (q+t • b) H (s-4) =
      ExitLine.line s v q + t • change m g v b H s := by
  funext i
  simp only [change,ExitLine.line,pos,sub_add_cancel,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.ExitFlight
