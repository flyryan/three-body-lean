import OpenTransferFlight

/-! Choose one finite generating family for both nested limits. -/
namespace Three.OpenTransfer
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


theorem simultaneous (J : Ideal Phase) (x : ℝ → ℝ → State)
    (p : ∀ P∈J, ∀ᶠ s in atTop, ∀ᶠ t in towards, RealPhase.observe (x s t) P = 0) :
    ∀ᶠ s in atTop, ∀ᶠ t in towards, J ≤ RingHom.ker (RealPhase.observe (x s t)) := by
  let _ := phase_noetherian
  obtain ⟨k,q,h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  have v : Ideal.span (Set.range q)=J := h
  have a : ∀ i, q i∈J := by
    rw [←v]
    exact fun i => Ideal.subset_span (Set.mem_range_self i)
  filter_upwards [eventually_all.mpr (fun i => p (q i) (a i))] with s j
  filter_upwards [eventually_all.mpr j] with t u
  rw [←v,Ideal.span_le,Set.range_subset_iff]
  exact u

end
end Three.OpenTransfer
