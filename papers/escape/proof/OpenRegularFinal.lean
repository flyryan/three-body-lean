import OpenRegularSmooth

/-! Positive dilation and decay along an outgoing straight line. -/
namespace Three.OpenRegular
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


lemma scale_piece (v q : Point) (n : 0 < s) (i : Edge) :
    piece v (s • q) i = s⁻¹ • piece v q i := by
  have b : factor v (s • q) i * s = s⁻¹ * factor v q i := by
    rw [OpenImpulse.factor,OpenImpulse.factor,ExitDirection.scale_center,ExitDirection.scale_size _ _ n,
      ←mul_add,←mul_assoc]
    simp only [mul_inv]
    have z := n.ne'
    field_simp
  rw [piece,piece,map_smul,smul_smul,b,ExitDirection.scale_size _ _ n,mul_inv,
    smul_add,smul_smul,smul_smul]

lemma scale (m : Data) (v q : Point) (g : ℝ) (n : 0 < s) :
    U m v g (s • q) = s⁻¹ • U m v g q := by
  simp only [OpenImpulse.U,tri,scale_piece _ _ n,map_smul,smul_add]

theorem disappears (p : Apart v) (m : Data) (q : Point) (g : ℝ) :
    Tendsto (fun s => U m v g (ExitLine.line s v q)) atTop (𝓝 0) := by
  have e : Ahead v v := fun i => by rw [center_self p]; exact zero_lt_one
  have r : Tendsto (fun s : ℝ => v+s⁻¹ • q) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x:=v)).add
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=q)))
  have f := (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (((smooth p e m g).continuousAt).tendsto.comp r)
  rw [zero_smul] at f
  apply f.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s n
  change s⁻¹ • U m v g (v+s⁻¹ • q) = _
  rw [←scale _ _ _ _ n,smul_add,smul_inv_smul₀ n.ne']
  rfl

end
end Three.OpenRegular
