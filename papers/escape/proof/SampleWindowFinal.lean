import SampleWindowBox

/-! A common scalar limit for these launches satisfies a polynomial equation in the clock. -/
namespace Three.SampleWindow
noncomputable section
open RealPhase ExitPlane ImpulseSieve SampleTerm SampleTuple SampleMode Filter Topology SampleSwap SampleLimit
variable {ι : Type} {J : Ideal Phase} {n : V ℝ} {x v q : Point} {d : ℝ} {U : Point → Point} {X Z : Input ι Point}


abbrev Slots := Idx ⊕ Idx

def criteria (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q : Point) (U : Point → Point)
    (F : Point → ℝ) (s a : ℝ) :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x z, accepted J n d v q U s t x z) ∧
  ∀ X Z : ℝ → Point, (∀ᶠ t in 𝓝[>] (0:ℝ), accepted J n d v q U s t (X t) (Z t)) →
    Tendsto (fun t => F (Z t)) (𝓝[>] (0:ℝ)) (𝓝 a)

def reading (F : Point → ℝ) :=
  ∀ {ι : Type} {Z : Input ι Point}, Row Z → Term (fun s t w => F (Z s t w))

theorem equation {F : Point → ℝ} {Y : ℝ → ℝ} (m : measurable U) (k : reading F)
    (a : ∀ᶠ s in atTop, criteria J n d v q U F s (Y s)) :
    ∃ p : Polynomial (Polynomial ℝ), p ≠ 0 ∧
      ∀ᶠ s in atTop, read (atClock s) (Y s) p = 0 := by
  have l := Row.coordinates (Sum.inl : Idx → Slots)
  have r := Row.coordinates (Sum.inr : Idx → Slots)
  refine SampleGraph.late (accepting m l r J n d v q) (k r) ?_
  filter_upwards [a] with s b
  constructor
  · filter_upwards [b.1] with t e
    obtain ⟨x,z,j⟩ := e
    exact ⟨Sum.elim x z,j⟩
  intro w u
  exact b.2 (fun t => w t ∘ Sum.inl) (fun t => w t ∘ Sum.inr) u

def difference (v z : Point) := cov v z .x - cov v z .y

theorem linear (v : Point) : reading (difference v) := by
  intro ι Z a
  exact ((Row.fixed (edgeAt v .x)).dot (a.edge .x)).sub
    ((Row.fixed (edgeAt v .y)).dot (a.edge .y))

end
end Three.SampleWindow
