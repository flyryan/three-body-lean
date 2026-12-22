import MixedGraphFinal

/-! Two simultaneous shrinking boxes retain exactly the prescribed first displacement. -/
namespace Three.MixedSample
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow MixedRead MixedGraph
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v}


lemma other (k : ∀ᶠ t in towards, MixedGraph.mirror T v q (U m v g) s t (P t) (R t)) :
    Tendsto (point P R) towards (𝓝 (ExitLine.line s v q,0)) := by
  have r := OpenBox.small (Q:=fun t => P t - ExitLine.line s v q)
    (k.mono fun _ u => u.2.2.1)
  have a : Tendsto P towards (𝓝 (ExitLine.line s v q)) := by
    simpa only [sub_add_cancel,zero_add] using r.add_const (ExitLine.line s v q)
  exact a.prodMk_nhds (OpenBox.small (k.mono fun _ u => u.2.2.2))

lemma displacement (l : ∀ᶠ t in towards,
    both J n d v q b T (U m v g) s t (Q t) (Z t) (P t) (R t)) :
    Tendsto (fun t => t⁻¹ • (point Q Z t - point P R t)) towards (𝓝 (b,0)) := by
  have j := OpenBox.small (Q:=fun t => t⁻¹ • (Q t-P t) - b)
    (l.mono fun _ u => u.2.2.1)
  have k := OpenBox.small (Q:=fun t => Z t - R t) (l.mono fun _ u => u.2.2.2)
  have a : Tendsto (fun t => t⁻¹ • (Q t-P t)) towards (𝓝 b) := by
    simpa only [sub_add_cancel,zero_add] using j.add_const b
  apply (a.prodMk_nhds k).congr'
  filter_upwards [self_mem_nhdsWithin] with t h₀
  refine Prod.ext rfl ?_
  change Z t - R t = t⁻¹ • (t • Z t-t • R t)
  rw [←smul_sub,inv_smul_smul₀ (show 0<t from h₀).ne']

end
end Three.MixedSample
