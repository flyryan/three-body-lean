import ExitFamilyFinal

/-! Pass a derivative estimate on an interval to pointwise limits. -/
namespace Three.ExitExchange
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t s x ε : ℝ} {F D : ℝ → ℝ → E} {C : ℝ → E} {d : E}


lemma estimate {I : Set ℝ} (a : Convex ℝ I) (u : s∈I) (v : x∈I)
    (c : Tendsto (fun t=> F t s) (𝓝[>] (0:ℝ)) (𝓝 (C s)))
    (e : Tendsto (fun t=> F t x) (𝓝[>] (0:ℝ)) (𝓝 (C x)))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y∈I, HasDerivAt (F t) (D t y) y ∧ ‖D t y-d‖ ≤ ε) :
    ‖C x-C s-(x-s) • d‖ ≤ ε * ‖x-s‖ := by
  refine le_of_tendsto ((e.sub c).sub_const ((x-s) • d)).norm ?_
  filter_upwards [h] with t b
  have z : ∀ y∈I, HasDerivWithinAt (fun y=>F t y-y • d) (D t y-d) I y := by
    intro y k
    have w:= (b y k).1.sub ((hasDerivAt_id' y).smul_const d)
    rw [one_smul] at w
    exact w.hasDerivWithinAt
  have l:= a.norm_image_sub_le_of_norm_hasDerivWithin_le z (fun y k=>(b y k).2) u v
  change ‖F t x-F t s-(x-s) • d‖ ≤ _
  rw [sub_smul,show F t x-F t s-(x • d-s • d)=F t x-x • d-(F t s-s • d) by abel]
  exact l

end
end Three.ExitExchange
