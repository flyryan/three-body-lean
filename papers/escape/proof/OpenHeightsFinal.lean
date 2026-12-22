import OpenHeightsLine

/-! Two genuine roots and one positive linear radius supply the late clock. -/
namespace Three.OpenHeights
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


theorem pair (p : Apart v) (u : ∀ i : Edge, i≠.z → impact v i q ≠ 0) :
    OpenTail.pair (center v q) (liftSq v q) (radius v q) :=
  fun i h=>⟨height p (u i h),Eventually.of_forall (quadratic p q i)⟩

lemma equal (p : Apart v) (h : Ahead v q) (z : impact v i q = 0) :
    size v q i = center v q i := by
  have a := size_sq v q i
  rw [flat p z,add_zero] at a
  exact (sq_eq_sq₀ (h.pos p i).le (h i).le).mp a

theorem linear (p : Apart v) (z : impact v i q = 0) :
    ∀ᶠ s in atTop, radius v q s i = s+center v q i := by
  filter_upwards [ahead p q] with s h
  change size v (ExitLine.line s v q) i=_
  rw [equal p h ((along_impact p q i s).trans z),OpenDirection.along p]

end
end Three.OpenHeights
