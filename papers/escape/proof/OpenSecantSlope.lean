import OpenPortalFinal

/-! Two points at the same placement, with the coupling and velocity changed together. -/
namespace Three.OpenSecant
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point}


def trial (v : Point) (g : ℝ) (Q R : ℝ → Point) (t : ℝ) : Bundle :=
  (g*t,Q t,v+t • R t)

def rest (v : Point) (Q : ℝ → Point) (t : ℝ) : Bundle :=
  (0,Q t,v)

lemma trial_limit (a : Tendsto Q towards (𝓝 x)) (b : Tendsto R towards (𝓝 z))
    (v : Point) (g : ℝ) :
    Tendsto (trial v g Q R) towards (𝓝 (0,x,v)) := by
  have h := vanishes.smul b
  rw [zero_smul] at h
  have j := h.const_add v
  rw [add_zero] at j
  have k := vanishes.const_mul g
  rw [mul_zero] at k
  exact k.prodMk_nhds (a.prodMk_nhds j)

lemma slope (b : Tendsto R towards (𝓝 z)) (v : Point) (Q : ℝ → Point) (g : ℝ) :
    Tendsto (fun t => t⁻¹ • (trial v g Q R t - rest v Q t)) towards (𝓝 (g,0,z)) := by
  have r : Tendsto (fun t : ℝ => ((g,0,R t):Bundle)) towards (𝓝 (g,0,z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds b)
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have u : t ≠ 0 := (show 0 < t from h).ne'
  have l : trial v g Q R t - rest v Q t = t • ((g,0,R t):Bundle) := by
    apply Prod.ext
    · change g*t-0=t*g
      ring
    apply Prod.ext
    · change Q t-Q t=t • (0:Point)
      rw [sub_self,smul_zero]
    change v+t • R t-v=t • R t
    rw [add_sub_cancel_left]
  rw [l,inv_smul_smul₀ u]

end
end Three.OpenSecant
