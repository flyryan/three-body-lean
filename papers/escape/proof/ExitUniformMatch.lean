import ExitUniformGlue

/-! Uniqueness compares the original and displaced solutions in the right order of quantifiers. -/
namespace Three.ExitUniform
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog ExitInput
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


theorem provide (a : TailChart.Branch m v 0 u)
    (p : TailChart.Branch m v (offset m v δ) h) (n : g≠0)
    (q : sector m g v b u f) :
    readings m g v b (offset m v δ) h f := by
  have w:=exchange (Z:=packet m g δ v b h) (large m g δ v b h) (fun s=>small p g s b) a.unique
  have y:=exchange (Z:=address g δ) (address_limit g δ) (address_cont g δ) q
  filter_upwards [w,y,eventually_gt_atTop (4:ℝ)] with s l z e
  filter_upwards [l,z,self_mem_nhdsWithin,(solution_near p g b).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with t j k pos r
  rw [packet,data_eq m v b n e] at j
  rw [ExitInput.read n e r (j (r.rescale (spot (s-4))))]
  exact k (div_ne_zero (ne_of_gt pos) (show s≠0 by linarith))

end
end Three.ExitUniform
