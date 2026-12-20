import MassFormSymmetric

/-! The tangent map of a free shift preserves the weighted position-velocity pairing. -/
namespace Three.MassForm
noncomputable section
open RealPhase PathForce ImpulseBridge Filter Topology
variable {m : Data} {x y q v w : Point} {p z : State} {r t : ℝ}


open LaunchChart

def omega (m : Data) (x y : State) := pair m x.1 y.2 - pair m x.2 y.1

def test (m : Data) (z : State) : State →L[ℝ] ℝ :=
  (against m z.2).comp (ContinuousLinearMap.fst ℝ Point Point) -
  (against m z.1).comp (ContinuousLinearMap.snd ℝ Point Point)

theorem test_apply (m : Data) (x z : State) : test m z x = omega m x z := rfl

theorem skew (m : Data) (x z : State) : omega m z x = -omega m x z := by
  unfold omega
  rw [swap m x.1,swap m x.2]
  ring

def kick (m : Data) (v : Point) (s : ℝ) (z : State) : State :=
  (z.1+s • jac m v z.2,z.2)

theorem kick_add (m : Data) (v : Point) (s t : ℝ) (z : State) :
    kick m v s (kick m v t z) = kick m v (t+s) z := by
  simp [kick,add_smul,add_assoc]

theorem transport (m : Data) (a : Apart v) (s : ℝ) (x z : State) :
    omega m (kick m v (-s) x) z=omega m x (kick m v s z) := by
  simp only [omega,kick,plus,times]
  rw [swap m x.2 (z.1+s • jac m v z.2),plus,times,symmetric m a x.2 z.2,swap m z.1 x.2]
  ring

theorem shift_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {u : Y → State} {b : Y → ℝ} (m : Data)
    (c : AnalyticAt ℝ b x) (f : AnalyticAt ℝ u x) (a : Apart (u x).2) :
    AnalyticAt ℝ (fun t => shiftBy m (b t) (u t)) x := by
  have v := analyticAt_snd.comp f
  have h := (PathForce.analytic m a).comp_of_eq v rfl
  exact ((analyticAt_fst.comp f).add (c.smul h)).prod v

theorem shift_rate {f : ℝ → State} (m : Data) (d : HasDerivAt f z 0)
    (a : Apart (f 0).2) (s : ℝ) :
    HasDerivAt (fun t => shiftBy m s (f t)) (kick m (f 0).2 s z) 0 := by
  have u : HasDerivAt (fun t => (f t).1) z.1 0 :=
    (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0 d
  have v : HasDerivAt (fun t => (f t).2) z.2 0 :=
    (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0 d
  exact (u.add ((vary m v a).const_smul s)).prodMk v

end
end Three.MassForm
