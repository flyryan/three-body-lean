import MixedSampleConvergence

/-! The two hypotheses concern only the terminal quadratic at each launch. -/
namespace Three.MixedSample
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow MixedRead MixedGraph
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v}


def primary (J : Ideal Phase) (n : V ℝ) (m : Data) (g d : ℝ)
    (v q : Point) (B : MixedRead.Test v) :=
  ∀ᶠ s in atTop, ∀ a : Portal m 1 (ExitLine.line s v q,v), ∀ Q Z : ℝ → Point,
    (∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t)) →
    candidate a g B Q Z

def auxiliary (T : Point →ₗ[ℝ] Point) (m : Data) (g : ℝ)
    (v q : Point) (B : MixedRead.Test v) :=
  ∀ᶠ s in atTop, ∀ a : Portal m 1 (ExitLine.line s v q,v), ∀ P R : ℝ → Point,
    (∀ᶠ t in towards, MixedGraph.mirror T v q (U m v g) s t (P t) (R t)) →
    candidate a g B P R

theorem common (p : Apart v) (j : primary J n m g d v q B)
    (k : auxiliary T m g v q B) (b : Point) :
    ∀ᶠ s in atTop, ∀ a : Portal m 1 (ExitLine.line s v q,v), ∀ Q Z P R : ℝ → Point,
      (∀ᶠ t in towards, both J n d v q b T (U m v g) s t (Q t) (Z t) (P t) (R t)) →
      Tendsto (fun t => B.linear (Z t-R t)/t) towards (𝓝 (predicted a g B b)) := by
  filter_upwards [j,k,OpenRay.late p q] with s e f r
  intro a Q Z P R l
  have u := l.mono fun _ i => i.1
  have w := l.mono fun _ i => i.2.1
  obtain ⟨h₁,h₂⟩ := OpenBox.pair u
  exact MixedRead.compare p r a g B (h₁.prodMk_nhds h₂) (other w) (displacement l)
    (e a Q Z u) (f a P R w)

end
end Three.MixedSample
