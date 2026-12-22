import TwinLimitSpeed

/-! Necessary algebraicity on every tied launch at equal end masses. -/
namespace Three.TwinLimit
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow PathForce OpenReading OpenBarrier RealPhase.Data TwinFlip
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {δ E : ℝ} {ℓ : V ℝ} {r : Snapshot}


def law (m : Data) (v b : Point) (g δ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, OpenTest.primitive f ∧
    ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ =>
      let X := ExitLine.line s v (offset m v δ) + t • b
      difference v (OpenRegular.field m v g (X,U m v g X))) (f s) 0

theorem necessary (e : m.m₁=m.m₃) (a : Thin m r E ℓ n) (k : Scales m g d 1)
    (p : Sol m g v b H) (w : Window v) (z : OpenTransfer.seed m r n g d v b H)
    (o : balance v=0) (c : TailChart.Branch m v (offset m v δ) h) :
    law m v b g δ := by
  have l : ∀ x, TwinFlip.flip (chord v) x=x → (quadratic v).value x=(quadratic v).value v := by
    intro x j
    change balance x/2=balance v/2
    rw [TwinFlip.equal j,o]
  exact TwinForce.necessary (preserves e _) k p w z (fixes o) l c (primary a k w o _)

def obstruction (m : Data) :=
  ∀ (v b : Point) (g δ : ℝ), Window v → balance v=0 → 0<g → 0<δ →
    law m v b g δ → difference v b = 0 ∧ edgeAt v .x ⋆₃ edgeAt b .y = edgeAt v .y ⋆₃ edgeAt b .x

theorem intercept (e : m.m₁=m.m₃) (y₀ : obstruction m)
    (a : Thin m r E ℓ n) (k : Scales m g d 1) (p : Sol m g v b H)
    (w : Window v) (z : OpenTransfer.seed m r n g d v b H) :
    difference v b=0 ∧ edgeAt v .x ⋆₃ edgeAt b .y = edgeAt v .y ⋆₃ edgeAt b .x := by
  have o := a.launch k p w z
  obtain ⟨δ,t,h,c⟩ := OpenTest.displaced m w.apart
  exact y₀ v b g δ w o (ExitDefect.positive k) t (necessary e a k p w z o c)

end
end Three.TwinLimit
