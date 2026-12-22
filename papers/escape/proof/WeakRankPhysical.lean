import WeakRankFamily

/-! A whole ordinary escaping motion and full rank at the prescribed launch, at every sufficiently weak coupling. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


structure Full (m : Data) (r : Snapshot) : Prop where
  flight : OpenFlight.Global m r
  rank : Patch.family (EndShift.reachable m r)

theorem weak (g : Eligible m p) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν → Full m (launch m d ν p) := by
  filter_upwards [OpenFlight.small m (FreeRank.clear g),family g] with k a b d ν e
  exact ⟨a d ν e,b d ν e⟩

theorem fast (g : Eligible m p) (hd : 0<d) :
    ∀ᶠ ν in atTop, Full m (launch m d ν p) := by
  have t : Tendsto (fun ν : ℝ => m.G/(d*ν^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop hd)
  filter_upwards [t.eventually (weak g), eventually_gt_atTop (0:ℝ)] with ν h v
  exact h d ν ⟨hd,v,by field_simp⟩

theorem large (g : Eligible m p) (v : 0<ν) :
    ∀ᶠ d in atTop, Full m (launch m d ν p) := by
  have t : Tendsto (fun d : ℝ => m.G/(d*ν^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (by positivity : 0<ν^2))
  filter_upwards [t.eventually (weak g), eventually_gt_atTop (0:ℝ)] with d h hd
  exact h d ν ⟨hd,v,by field_simp⟩

end
end Three.WeakRank
