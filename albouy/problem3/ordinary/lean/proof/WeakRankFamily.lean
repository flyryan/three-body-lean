import WeakRankGram

/-! Twelve actual physical variations give an analytic eight-dimensional family near the free limit. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


def shifts (i : Fin 12) : ℝ := i.val

theorem distinct : Function.Injective shifts := by
  intro a b e
  apply Fin.ext
  unfold shifts at e
  exact_mod_cast e

theorem by_shifts (g : Eligible m p) {s : Fin 12 → ℝ} (a : Function.Injective s) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν →
      Patch.family (EndShift.reachable m (launch m d ν p)) := by
  let Y := fun i => FreeImpulse.column m (s i) p
  let P : ∀ i, EndLoop.Variation m p (Y i) := fun i => Classical.choice (EndLoop.actual g (s i))
  exact CombineShifts.family P (fun i => timing m p (Y i)) Finset.univ
    (gram Y (FreeImpulse.injective g a))

theorem family (g : Eligible m p) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν →
      Patch.family (EndShift.reachable m (launch m d ν p)) :=
  by_shifts g distinct

end
end Three.WeakRank
