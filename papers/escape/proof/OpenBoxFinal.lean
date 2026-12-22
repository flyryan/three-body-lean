import OpenBoxLimit

/-! The velocity perturbation has a prescribed leading term. -/
namespace Three.OpenBox
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point}


theorem velocity (a : ∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t))
    (p : Apart v) (e : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun t => U m v g (Q t) + t • Z t) towards
      (𝓝 (U m v g (ExitLine.line s v q))) := by
  obtain ⟨u,w⟩ := pair a
  have h := ((OpenRegular.smooth p e m g).continuousAt.tendsto.comp u).add w
  rwa [add_zero] at h

theorem launch (a : ∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t))
    (p : Apart v) (e : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun t => (g*t,Q t,rate v (U m v g) t (Q t) (Z t)))
      towards (𝓝 (0,ExitLine.line s v q,v)) := by
  have h := vanishes.smul (velocity a p e)
  rw [zero_smul] at h
  have j := h.const_add v
  rw [add_zero] at j
  have k := vanishes.const_mul g
  rw [mul_zero] at k
  exact k.prodMk_nhds ((pair a).1.prodMk_nhds j)

end
end Three.OpenBox
