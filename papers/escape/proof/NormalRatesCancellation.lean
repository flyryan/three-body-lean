import NormalRatesFormula

/-! The derivative of the radius has no pole when the third edge vanishes. -/
namespace Three.NormalRates
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} {l' k' : ℝ}

lemma projection (p : Shape v x l k) (w : Window v) (h : balance v=0) :
    edgeAt x .x ⋆₃ edgeAt v .z=2*mid v*center v x .z := by
  have d : edgeAt v .z ⋆₃ edgeAt v .z=4*mid v:=NormalAxis.last h
  rw [p.first,p.last_center w,add_dot,mul_dot,mul_dot,d,end_x]
  ring

lemma length (w : Window v) (x : Point) :
    edgeAt x .x ⋆₃ edgeAt v .x=center v x .x*ImpulseSieve.speed v .x := by
  rw [center,div_mul_cancel₀ _ (speed_ne w.apart .x),ExitPlane.cov,dot_comm]

lemma center_rate (u : Shape v y l' k') (w : Window v) :
    center v y .x=l'+2*mid v*k'/ImpulseSieve.speed v .x := by
  rw [center,ExitPlane.cov,u.first,dot_add,dot_mul,dot_mul,end_x]
  change (l'*ImpulseSieve.speed v .x + _)/_=_
  rw [add_div,mul_div_cancel_right₀ _ (speed_ne w.apart .x)]
  ring

theorem cancellation (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    rateR v x .x (OpenImpulse.U m v g x)=
      (NormalDrive.along m v x l g * center v x .x+
        2*mid v*(center v x .z*kept m v x l k g + m.m₁*ExitColumn.wt v g .z)/ImpulseSieve.speed v .x)/size v x .x := by
  rw [rateR_apply,(NormalDrive.shape e w h p a g).first,dot_add,dot_mul,dot_mul,
    length w,projection p w h,extra]
  congr 1
  have q:=(a .z).ne'
  have d:=speed_ne w.apart .x
  field_simp
end
end Three.NormalRates
