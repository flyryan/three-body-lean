import RayRegionStable

/-! Near any ordered noncentral point the two open-triangle exclusions cover every noncollinear diagram. -/
namespace Three.RayRegion
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {i : Edge}

theorem near (r : Ordered v e x y) (h : Irregular m x y) :
    ∀ᶠ z in 𝓝 v, Area m z := by
  have c (i) := (ExitVariation.length_cont i).continuousAt (x:=v)
  have ne (i j : Edge) (l : RayFrame.gaps x y i ≠ RayFrame.gaps x y j) :
      ∀ᶠ w in 𝓝 v, speed w i ≠ speed w j := by
    apply ((c i).ne_iff_eventually_ne (c j)).mp
    intro p
    apply l
    rw [←r.length,←r.length]
    exact congrArg Real.sqrt p
  have a : 0 < edgeAt v .x ⋆₃ edgeAt v .y := by
    rw [r.first,r.second,mul_dot,dot_mul,r.unit,mul_one]
    exact mul_pos r.left r.right
  have f : ∀ᶠ w in 𝓝 v, m.m₁=m.m₃ → speed w .x ≠ speed w .y := by
    by_cases eq : m.m₁=m.m₃
    · filter_upwards [ne .x .y (RayCenter.unequal h eq)] with z j using fun _=>j
    exact Eventually.of_forall fun _ q=>(eq q).elim
  have j (i) := change v (show 0<first v by rw [first,r.length];exact r.left)
    (show 0<second v by rw [second,r.length];exact r.right) m i
  have k : Irregular m (first v) (second v) := by
    rw [first,second,r.length,r.length]
    exact h
  filter_upwards [inner.continuousAt.eventually (lt_mem_nhds a),
    ne .x .z (ne_of_lt (lt_add_of_pos_right _ r.right)),
    ne .y .z (ne_of_lt (lt_add_of_pos_left _ r.left)),
    f, ((j .y).ne_iff_eventually_ne (j .x)).mp k] with w i j l p q
  exact ⟨i,j,l,p,q⟩

end
end Three.RayRegion
