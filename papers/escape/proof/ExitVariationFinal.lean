import ExitVariationPointwise

/-! A pointwise displaced flight with the Newtonian acceleration rules out all degrees. -/
namespace Three.ExitVariation
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology Set ExitLift ExitPlane ImpulseSieve ExitLine ExitRead 
variable {v w q x y : Point} {m : Data} {δ g s t : ℝ} {j : Edge}
  {G D : ℝ → Point} {f : MvPolynomial Edge ℝ}


open ExitLowest
def nearby (v q : Point) (G : ℝ→Point) (f : MvPolynomial Edge ℝ) :=
  ∀ᶠ s in atTop, ∃ Y : ℝ→Point, Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (G s)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), MvPolynomial.eval (scaled t (line s v q+t • Y t)) f=0

theorem test (h : Scalene v) (d : δ≠0) (n : g≠0)
    (p : ODE m g v (offset m v δ) G D)
    (z : nearby v (offset m v δ) G f) : f=0 := by
  refine ExitRead.independent h d n (project p v) (project p _) ?_
  filter_upwards [z] with s e
  obtain ⟨Y,hY,j⟩:=e
  refine ⟨correction (line s v (offset m v δ)) Y,?_,?_⟩
  · intro i
    have a:=limit (line s v (offset m v δ)) hY i
    rw [direction] at a
    exact a
  filter_upwards [j] with t ht
  rwa [expand] at ht

end
end Three.ExitVariation
