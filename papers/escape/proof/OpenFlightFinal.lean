import OpenFlightJoin

/-! A joint statement in the launch and coupling, with ordinary time on the whole line. -/
namespace Three.OpenFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair LaunchChart Filter Topology Set
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {f g : ℝ → State} {I : Set ℝ}


def Global (m : Data) (x : Snapshot) :=
  ∃ f, m.Motion univ f ∧ bodies m (f 0) = x ∧
    m.CartesianMotion univ (fun t => (bodies m (f t)).1) (fun t => (bodies m (f t)).2) ∧
    Escapes 1 f ∧ Escapes (-1) f

theorem global_of_both (b : Both m (stretch d ν x)) : Global m (launch m d ν x) := by
  obtain ⟨f,h,u,v,w⟩ := b
  exact ⟨f,h,congrArg (bodies m) u,h.lift,v,w⟩

theorem near (m : Data) (f : Clear p) :
    ∀ᶠ z in 𝓝 ((0,p) : Bundle), ∀ d ν, Scales m z.1 d ν → Global m (launch m d ν z.2) := by
  have a := near_side m (show (1:ℝ)^2=1 by norm_num) f
  have b := near_side m (show (-1:ℝ)^2=1 by norm_num) f
  filter_upwards [a,b] with z u v d ν e
  exact global_of_both (combine (u d ν e) (v d ν e))

theorem small (m : Data) (f : Clear p) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν → Global m (launch m d ν p) := by
  have t : Tendsto (fun k : ℝ => (k,p)) (𝓝 0) (𝓝 ((0,p) : Bundle)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact t.eventually (near m f)

theorem large (m : Data) (f : Clear p) {ν : ℝ} (v : 0<ν) :
    ∀ᶠ d in atTop, Global m (launch m d ν p) := by
  have t : Tendsto (fun d : ℝ => m.G/(d*ν^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (by positivity : 0<ν^2))
  filter_upwards [t.eventually (small m f), eventually_gt_atTop (0:ℝ)] with d h hd
  exact h d ν ⟨hd,v,by field_simp⟩

end
end Three.OpenFlight
