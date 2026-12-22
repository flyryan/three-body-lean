import ExitFlightLimit

/-! Reference flights at every sufficiently small positive coupling. -/
namespace Three.ExitFlight
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


def readings (m : Data) (g : ℝ) (v b q : Point) (h : Params→Track)
    (f : MvPolynomial Edge ℝ) :=
  ∀ᶠ s in atTop,∀ᶠ t in 𝓝[>] (0:ℝ),
    MvPolynomial.eval (ExitVariation.scaled t (pos m (g*t) v (q+t • b) (h (inputs g v b q t)) (s-4))) f=0

theorem family (p : Scalene v) (d : δ≠0) (n : g≠0)
    (l : TailChart.Branch m v (offset m v δ) h)
    (u : readings m g v b (offset m v δ) h f) : f=0 := by
  let q:=offset m v δ
  refine ExitVariation.test p d n (correction_ode (solution (safe p m d) m) g b) ?_
  filter_upwards [u,eventually_gt_atTop (1:ℝ)] with s e a
  refine ⟨fun t=>change m g v b (h (inputs g v b q t)) s,limit l g b a,?_⟩
  filter_upwards [e] with t v
  rwa [factor] at v

end
end Three.ExitFlight
