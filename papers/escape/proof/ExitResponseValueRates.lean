import ExitNormalFieldFinal

/-! Differentiate the velocity and position corrections in the dilation parameter. -/
namespace Three.ExitResponseValue
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma rate (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    HasDerivAt (fun t=>W m g v b q h t s) (ExitIncrement.rate m g v b q h s) 0 := by
  have i : -3<s-4:=by linarith
  have a := varyM (ExitParameters.analytic c g b).differentiableAt.hasDerivAt (index i)
  rw [index_def] at a
  have x := ((a.const_smul (2*g)).const_sub
    (v-(g*clock (s-4)^2) • A m v)).sub_const v
  exact x

lemma position (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    HasDerivAt (fun t=>X m g v b q h t s) (Z m g v b q h 0 s) 0 := by
  have a := ((hasDerivAt_id' (0:ℝ)).smul
    (change_an c g b e).differentiableAt.hasDerivAt).const_add (ExitLine.line s v q)
  simp only [one_smul,zero_smul,zero_add] at a
  simp_rw [X_eq]
  exact a

theorem response (p : Scalene v) (c : TailChart.Branch m v q h)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) (e : 1<s) :
    ExitResponse.C m g v b q h s=ExitIncrement.rate m g v b q h s-
      DU m v g (ExitLine.line s v q) (Z m g v b q h 0 s) := by
  have n : ExitImpulse.regular v (X m g v b q h 0 s) := by rwa [X_zero]
  have j := ExitImpulse.derivative p (ExitResponseValue.position c g b e) n m g
  have k := ((ExitResponseValue.rate c g b e).sub j).deriv
  rw [X_zero] at k
  exact k

end
end Three.ExitResponseValue
