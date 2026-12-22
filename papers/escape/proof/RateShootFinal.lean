import RateShootMap

/-! Large position dilates at a fixed scalene relative velocity admit an ordinary future ray, with the initial values specified exactly. -/
namespace Three.RateShoot
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid ExitPlane PathForce TailKernel TailChart TailFlight TailPair LaunchChart
variable {m : Data} {q v b : Point} {x : State} {d g : ℝ} {H : Track}


def escapes (m : Data) (q v : Point) :=
  ∃ (I : Set ℝ) (p w : ℝ → Triple) (b : Point),
    m.CartesianMotion I p w ∧ Ici (0:ℝ) ⊆ I ∧ Scalene b ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b) ∧
      (p 0).pair=q ∧ (w 0).pair=v

lemma realizes (a : ExitEntry.fits m (q,v)) : escapes m q v := by
  obtain ⟨b,x,k,d,H,t,s,g,r⟩:=a
  have u:=TailFlight.ordinary g s (one_pow 2)
  refine ⟨_,_,_,b,u.lift,?_,t,?_,?_,?_⟩
  · exact fun w i=>by simpa only [one_mul] using s.ray (one_pow 2) w i
  · simpa only [body_pair] using! ExitWitness.limit g s
  · rw [body_pair,r]
  rw [body_pair,r]

theorem large (m : Data) (h : Clear (q,v)) (a : Scalene v) :
    ∀ᶠ d : ℝ in atTop,escapes m (d • q) v :=
  (fits m h a).mono fun _=>realizes

end
end Three.RateShoot
