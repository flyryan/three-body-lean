import ExitSlopeFactor

/-! Differentiate the projected primitive at a general regular point. -/
namespace Three.ExitSlope
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse ExitNormalField
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma component_value (v q : Point) (i : Edge) :
    proj v (piece v q i)=factor v i q • edgeAt (ExitTransverse.cut v q) i := by
  rw [piece,map_add,map_smul,map_smul,flat (ExitTransverse.first v),
    smul_zero,zero_add,beta,impact_apply,map_smul,map_sub,map_smul,
    flat (ExitTransverse.first v),smul_zero,sub_zero,ExitNormalField.edge,factor,div_eq_mul_inv,mul_smul]

set_option maxHeartbeats 520000 in
theorem derivative (p : Scalene v) (e : ExitImpulse.regular v q) (i : Edge) (Y : Point) :
    proj v (ExitImpulse.diff v q i Y)=factor v i q • edgeAt (ExitTransverse.cut v Y) i +
      slope v i q Y • edgeAt (ExitTransverse.cut v q) i := by
  let f:=fun r:ℝ=>q+r • Y
  have k : HasDerivAt f Y 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add q
  have a : f 0=q := by simp [f]
  have w : ExitImpulse.regular v (f 0) := by rwa [a]
  have b := (analytic p w i).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 k
  have d := b.smul (ExitAngle.read ((ExitTransverse.cut v).hasFDerivAt.comp_hasDerivAt 0 k)
    (component i))
  have l:=ExitAngle.vector (edge_rate p k w.apart (w i).ne') (proj v)
  simp_rw [component_value] at l
  have u:=l.unique d
  simp only [Function.comp_apply,a] at u
  exact u

end
end Three.ExitSlope
