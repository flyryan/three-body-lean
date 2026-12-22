import ExitSpinWeightsData

/-! Opposite heights give unequal contributions by scaleness. -/
namespace Three.ExitSpinWeights
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


lemma sum_ne (p : Scalene v) (m : Data) (a : g≠0) (r : e≠l) (t : f≠l) (c : f≠e)
    (k : alt m v f= -alt m v e) :
    (chart m v g).wt e l+(chart m v g).wt f l≠0 := by
  rw [off m v g r,off m v g t,k,neg_mul,div_neg,←sub_eq_add_neg,←sub_div]
  refine div_ne_zero (sub_ne_zero.mpr ?_) (mul_ne_zero (live p m e) (live p m l))
  intro u
  have z:=mul_right_cancel₀ (weight_ne p a l) u
  have w:=mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m.h₁.ne' m.h₂.ne') m.h₃.ne') z
  exact p.different c (mul_left_cancel₀ a w.symm)

end
end Three.ExitSpinWeights
