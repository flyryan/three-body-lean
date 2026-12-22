import OpenReadingFinal

/-! The reference family is admissible in the two shrinking boxes. -/
namespace Three.OpenEquation
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane OpenSecant OpenReading
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point} {h : Params → Track} {b : Point}


def samples (J : Ideal Phase) (n : V ℝ) (m : Data) (g d : ℝ) (v b q : Point) (h : Params → Track) :=
  ∀ᶠ s in atTop, ∀ᶠ t in towards,
    chosen J n (ExitClock.scaled m g v b q h d s t).1 (ExitClock.scaled m g v b q h d s t).2

def lock (J : Ideal Phase) (n : V ℝ) (m : Data) (g d : ℝ) (v q : Point) :=
  ∀ᶠ s in atTop, ∀ a : Portal m 1 (ExitLine.line s v q,v), ∀ Q Z : ℝ → Point,
    (∀ᶠ t in towards, accepted J n d v q (U m v g) s t (Q t) (Z t)) →
    ∀ᶠ t in towards, balance (a.W (test m g v Q Z t)).2 = balance v

lemma rate_exact (a : t ≠ 0) :
    rate v (U m v g) t (ExitFamily.X m g v b q h t s)
      (OpenResponse.divided m g v b q h t s) = ExitFamily.Y m g v b q h t s := by
  rw [SampleWindow.rate,OpenResponse.divided,smul_inv_smul₀ a,OpenResponse.gap,ExitFamily.Y_eq]
  congr 2
  abel

theorem witness (p : Apart v) (c : TailChart.Branch m v q h)
    (u : samples J n m g d v b q h) :
    ∀ᶠ s in atTop, ∀ᶠ t in towards, accepted J n d v q (U m v g) s t
      (ExitFamily.X m g v b q h t s) (OpenResponse.divided m g v b q h t s) := by
  filter_upwards [u,OpenResponse.limit p c g b,eventually_gt_atTop (1:ℝ)] with s us ls e
  have a := (ExitParameters.change_an c g b e).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [us,OpenBox.large a,OpenBox.large ls,self_mem_nhdsWithin] with t w x y z
  refine ⟨?_,?_,y⟩
  · rw [rate_exact (show 0<t from z).ne']
    exact w
  · rw [ExitFamily.X_eq,add_sub_cancel_left]
    exact x

end
end Three.OpenEquation
