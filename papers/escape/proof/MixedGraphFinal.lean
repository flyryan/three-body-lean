import MixedGraphWitness

/-! A common quotient for the paired observations has a polynomial equation. -/
namespace Three.MixedGraph
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow SampleTerm SampleTuple SampleMode SampleSwap SampleLimit
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {ι : Type} {X Y A D : Input ι Point} {U : Point → Point} {L : Point →ₗ[ℝ] ℝ} {T : Point →ₗ[ℝ] Point}


abbrev Keys := Slots ⊕ Slots

def criteria (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q b : Point)
    (T : Point →ₗ[ℝ] Point) (U : Point → Point) (L : Point →ₗ[ℝ] ℝ) (s k : ℝ) :=
  (∀ᶠ t in towards, ∃ x z y w, both J n d v q b T U s t x z y w) ∧
  ∀ X Z Y W : ℝ → Point, (∀ᶠ t in towards,
    both J n d v q b T U s t (X t) (Z t) (Y t) (W t)) →
      Tendsto (fun t => L (Z t - W t) / t) towards (𝓝 k)

theorem equation {K : ℝ → ℝ} (u : measurable U)
    (a : ∀ᶠ s in atTop, criteria J n d v q b T U L s (K s)) :
    ∃ f : Polynomial (Polynomial ℝ), f ≠ 0 ∧
      ∀ᶠ s in atTop, read (atClock s) (K s) f = 0 := by
  let x : Idx → Keys := fun i => Sum.inl (Sum.inl i)
  let z : Idx → Keys := fun i => Sum.inl (Sum.inr i)
  let y : Idx → Keys := fun i => Sum.inr (Sum.inl i)
  let w : Idx → Keys := fun i => Sum.inr (Sum.inr i)
  have g := encode_both u (Row.coordinates x) (Row.coordinates z)
    (Row.coordinates y) (Row.coordinates w) J n d v q b T
  have c := (scalar L ((Row.coordinates z).sub (Row.coordinates w))).mul Term.scale.inv
  refine SampleGraph.late g c ?_
  filter_upwards [a] with s h₀
  constructor
  · filter_upwards [h₀.1] with t t₀
    obtain ⟨X,Z,Y,W,i⟩ := t₀
    exact ⟨Sum.elim (Sum.elim X Z) (Sum.elim Y W),i⟩
  intro f e
  simpa only [div_eq_mul_inv] using
    h₀.2 (fun t => f t ∘ x) (fun t => f t ∘ z) (fun t => f t ∘ y) (fun t => f t ∘ w) e

end
end Three.MixedGraph
