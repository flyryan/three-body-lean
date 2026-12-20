import SpinEnergyMatch

/-! An explicit feasible size attaining the prescribed angular momentum magnitude. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


theorem size_eq (e : ImpulseBridge.Eligible m p) (a : fits m p h w) :
    h * size m p h w = root m p h w := by
  rw [size,←mul_div_assoc]
  exact (div_eq_iff (mul_pos (positive e) a.2.1).ne').mpr (equation a).symm

theorem feasible (e : ImpulseBridge.Eligible m p) (a : fits m p h w) :
    FixedEnergy.feasible m p h (size m p h w) := by
  refine ⟨div_pos (mul_pos a.1 (ScaleFamily.positive e).1) (mul_pos (positive e) a.2.1),?_⟩
  rw [size_eq e a]
  linarith [positive (h:=h) (w:=w) e]

theorem realize (e : ImpulseBridge.Eligible m p) (a : fits m p h w) :
    momentum m (FixedEnergy.start m p h (size m p h w)) = w := by
  have t := (ScaleFamily.positive e).1
  have k := (positive (h:=h) (w:=w) e)
  have b := a.2.1
  rw [scaled e (feasible e a),size_eq e a,size]
  field_simp

theorem necessary (e : ImpulseBridge.Eligible m p) (g : FixedEnergy.feasible m p h d)
    (l : 0 < J m p) :
    fits m p h (momentum m (FixedEnergy.start m p h d)) := by
  have k := (ScaleFamily.positive e).1
  refine ⟨?_,l,?_⟩
  · rw [scaled e g]
    exact div_pos (mul_pos (mul_pos g.1 (by linarith [g.2])) l) k
  rw [identify e g,profile,mul_assoc (4:ℝ),mul_div_cancel₀ _ k.ne']
  linarith [mul_nonneg (_root_.sq_nonneg (2*h*d + ScaleFamily.potential m p)) l.le]

end
end Three.SpinEnergy
