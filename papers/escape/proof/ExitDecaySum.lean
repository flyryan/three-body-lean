import ExitDecayAtTop

/-! All three impulse terms decay at infinity. -/
namespace Three.ExitDecay
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma small (p : Scalene v) (q : Point) (i : Edge) :
    Tendsto (fun s:ℝ=>(size v (ExitLine.line s v q) i)⁻¹) atTop (𝓝 0) := by
  have h:=tendsto_inv_atTop_zero.div (whole p q i) one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  change s⁻¹ / (s⁻¹ * size v (ExitLine.line s v q) i) = _
  simpa only [mul_one,one_div] using
    mul_div_mul_left 1 (size v (ExitLine.line s v q) i) (inv_ne_zero a.ne')

lemma piece_zero (p : Scalene v) (q : Point) (i : Edge) :
    Tendsto (fun s=>piece v (ExitLine.line s v q) i) atTop (𝓝 0) := by
  have l:=((small p q i).smul (tendsto_const_nhds (x:=edgeAt v i))).add
    ((tilt_zero p q i).smul (tendsto_const_nhds (x:=beta v q i)))
  rw [zero_smul,zero_smul,zero_add] at l
  apply l.congr'
  filter_upwards with s
  rw [piece,(ExitAngle.motion p q s i).2.2.2]

theorem disappears (p : Scalene v) (m : Data) (q : Point) (g : ℝ) :
    Tendsto (fun s=>ExitImpulse.U m v g (ExitLine.line s v q)) atTop (𝓝 0) := by
  have l (i : Edge) :
      Tendsto (fun s=>act m v g i (piece v (ExitLine.line s v q) i)) atTop (𝓝 0) := by
    have a:=(act m v g i).continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at a
    exact a.comp (piece_zero p q i)
  simp only [ExitImpulse.U,tri]
  simpa only [zero_add] using ((l .x).add (l .y)).add (l .z)

end
end Three.ExitDecay
