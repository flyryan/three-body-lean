import ExitUniformNeighborhood

/-! The normalized solution stays in the uniqueness neighborhood at the required dates. -/
namespace Three.ExitUniform
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog ExitInput
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def packet (m : Data) (g δ : ℝ) (v b : Point) (h : Params→Track) (s t : ℝ) :
    Params × Track :=
  (anchor m g v b (address g δ s t),
    scale (h (inputs g v b (offset m v δ) t)) (spot (s-4)))

lemma anchor_cont (m : Data) (g : ℝ) (v b : Point) : Continuous (anchor m g v b) := by
  unfold anchor
  fun_prop

lemma small (p : TailChart.Branch m v (offset m v δ) h) (g s : ℝ) (b : Point) :
    ContinuousAt (packet m g δ v b h s) 0 := by
  have l := (p.analytic.comp_of_eq (ExitFlight.regular g v b (offset m v δ))
    (ExitFlight.at_zero g v b (offset m v δ))).continuousAt
  exact ((anchor_cont m g v b).continuousAt.comp (address_cont g δ s)).prodMk_nhds
    ((scaled_cont _).continuousAt.comp l)

lemma large (m : Data) (g δ : ℝ) (v b : Point) (h : Params→Track) :
    Tendsto (fun s=>packet m g δ v b h s 0) atTop
      (𝓝 (((0:ℝ),v,(0:Point)),drive m 0 v 0)) := by
  have a:=((anchor_cont m g v b).tendsto 0).comp (address_limit g δ)
  rw [show anchor m g v b 0=(0,v,0) by simp [anchor]] at a
  let H := h (inputs g v b (offset m v δ) 0)
  have k:=((scale_cont H).tendsto 0).comp (spot_limit.comp shift)
  rw [show scale H 0=drive m 0 v 0 by
    rw [drive_zero,scale,show ((0:J):ℝ)=0 from rfl,zero_smul]] at k
  exact a.prodMk_nhds k

end
end Three.ExitUniform
