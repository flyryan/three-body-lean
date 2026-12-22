import ExitBothFinal

/-! Strict differentiation controls a moving base point and a moving displacement. -/
namespace Three.ExitDifferential
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse Asymptotics
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x y : E} {w z : α → E}
  {f : E → F} {A : E →L[ℝ] F}

theorem moving (p : HasStrictFDerivAt f A x)
    (a : Tendsto w l (𝓝 x)) (b : Tendsto z l (𝓝 x))
    (r : Tendsto (fun i=>t₀ i • (w i-z i)) l (𝓝 y)) :
    Tendsto (fun i=>t₀ i • (f (w i)-f (z i))) l (𝓝 (A y)) := by
  have j := p.isLittleO.comp_tendsto (a.prodMk_nhds b)
  have k := (isBigO_refl t₀ l).smul_isLittleO j
  have u := (isLittleO_one_iff ℝ).mp (k.trans_isBigO (r.isBigO_one ℝ))
  have g := u.add (A.continuous.continuousAt.tendsto.comp r)
  rw [zero_add] at g
  simpa only [Function.comp_apply,smul_sub,map_sub,map_smul,sub_add_cancel] using g

end
end Three.ExitDifferential
