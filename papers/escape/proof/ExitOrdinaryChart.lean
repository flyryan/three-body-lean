import ExitResultFinal

/-! Move phase readings from the scaled solution to any arc through one of its states. -/
namespace Three.ExitOrdinary
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitSensor
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple}


theorem at_chart (c : m.Motion I z) (i : s∈I) (a : fits m (z s)) :
    ∃ x : Label → Phase, ∀ f : MvPolynomial Label ℝ,
      (∀ t ∈ I, RealPhase.observe (z t) (MvPolynomial.eval₂Hom sc x f) = 0) → f = 0 := by
  obtain ⟨u,w,k,d,h,t,r,e,g⟩ := a
  have p : k≠0 := by
    intro n
    apply m.hG.ne'
    rw [r.coupling,n,zero_mul,zero_mul]
  obtain ⟨A,B,M,N,x,_,_,q⟩ := ExitResult.chart e t r.distance p (one_ne_zero : (1:ℝ)≠0)
  refine ⟨x,fun f l=>q f ?_⟩
  have y := ExitTransfer.exchange c i (TailFlight.ordinary e r (show (1:ℝ)^2=1 by norm_num))
    (show (0:ℝ)∈times 1 d 1 by norm_num [times]) g.symm l
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T q
  have v : TailFlight.factor 1 d 1 * (d*T)=T := by
    have dd:=r.distance.ne'
    rw [TailFlight.factor];field_simp
  have j : d*T ∈ times 1 d 1:=by
    change -3 < TailFlight.factor 1 d 1 * (d*T)
    rw [v];linarith
  have o := y _ j
  simp only [run,v,one_mul,one_smul] at o
  exact o

theorem any (c : m.Motion I z) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : flight v z) :
    ∃ x : Label → Phase, ∀ f : MvPolynomial Label ℝ,
      (∀ t ∈ I, RealPhase.observe (z t) (MvPolynomial.eval₂Hom sc x f) = 0) → f = 0 := by
  obtain ⟨s,i,a⟩ := (j.and (ExitSpeed.represented c j h l)).exists
  exact at_chart c i a

end
end Three.ExitOrdinary
