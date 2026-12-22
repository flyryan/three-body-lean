import ExitMotionHit

/-! Exact match of the two states at one ordinary time. -/
namespace Three.ExitMotion
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d s₀ : ℝ} {J : Set ℝ} {y : ℝ→State}


def starts (m : Data) (x : State) :=
  ∃ v b g d H,Scales m g d 1 ∧ Sol m g v b H ∧ run m g v b H 1 d 1 0=x

lemma arrive (m : Data) {r : ℝ} (hr : 0<r) (e : Hit m (normalize m r x)) :
    starts m x := by
  obtain ⟨a,b,H,l,j⟩:=e
  refine ⟨a,b,m.G*r,r⁻¹,H,⟨inv_pos.mpr hr,one_pos,?_⟩,l,?_⟩
  · rw [one_pow,mul_one,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  change entry m (m.G*r) a b H 1 = (r • x.1,x.2) at j
  rw [initial,j,TailPair.stretch]
  simp [inv_smul_smul₀ hr.ne']

theorem late (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart v) (l : ExitSpeed.flight v z) : ∀ᶠ t in atTop,starts m (z t) := by
  have r:= normalize_limit m l (ExitSpeed.velocity c j h l)
  filter_upwards [r.eventually (neighborhood m h),eventually_gt_atTop (0:ℝ)] with t e a
  exact arrive m (mul_pos (by norm_num) (inv_pos.mpr a)) e

end
end Three.ExitMotion
