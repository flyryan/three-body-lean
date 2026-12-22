import ExitDirectionFinal

/-! Normalize the free distance and the projected parameter by time. -/
namespace Three.ExitDecay
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma index (h : Scalene v) (q : Point) (i : Edge) :
    Tendsto (fun s:ℝ=>s⁻¹*center v (ExitLine.line s v q) i) atTop (𝓝 1) := by
  have p : Tendsto (fun s:ℝ=>1+s⁻¹*center v q i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_inv_atTop_zero.mul_const (center v q i))
  apply p.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  rw [free_center h,mul_add,inv_mul_cancel₀ a.ne']

lemma whole (p : Scalene v) (q : Point) (i : Edge) :
    Tendsto (fun s:ℝ=>s⁻¹*size v (ExitLine.line s v q) i) atTop (𝓝 1) := by
  have r : Continuous (fun x:Point=>size v x i) :=
    (ExitVariation.length_cont i).sqrt.div_const _
  have e : Tendsto (fun s:ℝ=>v+s⁻¹ • q) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x:=v)).add
      ((tendsto_inv_atTop_zero : Tendsto (fun s:ℝ => s⁻¹) atTop (𝓝 0)).smul (tendsto_const_nhds (x:=q)))
  have l:= (r.tendsto v).comp e
  rw [show size v v i=1 from div_self (p.apart i)] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  rw [←scale_size _ _ (inv_pos.mpr a),ExitLine.line,smul_add,smul_smul,
    inv_mul_cancel₀ a.ne',one_smul]
  rfl

lemma tilt_zero (p : Scalene v) (q : Point) (i : Edge) :
    Tendsto (fun s:ℝ=>tilt v (ExitLine.line s v q) i) atTop (𝓝 0) := by
  have a:=(index p q i).div (whole p q i) one_ne_zero
  have l:=(tendsto_const_nhds (x:=(1:ℝ))).sub a
  rw [div_one,sub_self] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s b
  change 1 - (s⁻¹ * center v (ExitLine.line s v q) i) / (s⁻¹ * size v (ExitLine.line s v q) i) = _
  rw [mul_div_mul_left _ _ (inv_ne_zero b.ne')]
  rfl

end
end Three.ExitDecay
