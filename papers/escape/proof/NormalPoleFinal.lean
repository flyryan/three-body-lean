import NormalPoleReading

/-! The cubic coefficient vanishes precisely when the two squared heights agree. -/
namespace Three.NormalPole
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma wt_ne (w : Window v) (u : 0<g) (i : Edge) : ExitColumn.wt v g i ≠ 0 :=
  mul_ne_zero u.ne' (pow_ne_zero 3 (inv_ne_zero (w.apart i)))

theorem iff_squares (m : Data) (w : Window v) (h : balance v=0) (b : Point) (u : 0<g) :
    three m v b g = 0 ↔ ImpulseSieve.area b v .x ^ 2=ImpulseSieve.area b v .y ^ 2 := by
  have d : 2*m.m₁*m.m₂^2*side v*ExitColumn.wt v g .x*ExitColumn.wt v g .z≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero m.h₁.ne') (pow_ne_zero 2 m.h₂.ne'))
      (side_pos w h).ne') (wt_ne w u .x)) (wt_ne w u .z)
  rw [three,mul_eq_zero,or_iff_left d,amount,mul_eq_zero,or_iff_right (neg_ne_zero.mpr m.h₁.ne'),
    sub_eq_zero]
end
end Three.NormalPole
