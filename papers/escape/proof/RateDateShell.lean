import RateVirialFinal

/-! A sphere of admissible velocities cannot collapse to an instantaneous rotation at zero angular momentum and nonnegative energy. -/
namespace Three.RateDate
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid ExitPlane
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


lemma spinning (a : (q,u)∈m.shell E ℓ) (g : 0≤E) (h : instant q u) : ℓ≠0 := by
  intro l
  obtain ⟨ω,k⟩:=RateVirial.rotation a.1.2.1 a.1.2.2 h
  have v : m.angular q u=0:=a.2.2.trans l
  change u=RealPhase.Data.Radial.rotated q ω at k
  rw [k] at v
  have x : m.kinetic u=0 := by
    rw [k,RealPhase.Data.Radial.idle v]
    simp [kinetic]
  have e : m.kinetic u-m.potential q=E := a.2.1
  rw [x] at e
  have f:=RateVirial.positive m a.1.1
  linarith

lemma ambient (m : Data) (E : ℝ) (ℓ : V ℝ) : slice m E ℓ 0=m.shell E ℓ := by
  ext r
  exact ⟨fun y=>y.1,fun y=>⟨y,by simp [inPlane]⟩⟩

lemma filled (c : m.CartesianMotion I p w) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (a : Scalene b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) :
    ∃ n : V ℝ, Trace.hull m (p s,w s)=slice m E ℓ n := by
  rcases ExitLaw.classify c i j a l k with ⟨_,_,u⟩|⟨n,_,_,u⟩
  · exact ⟨0,u.1.trans (ambient _ _ _).symm⟩
  exact ⟨n,u.1⟩

end
end Three.RateDate
