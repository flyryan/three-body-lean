import NormalRestLine

/-! No radial denominator remains in the omitted part of the reading. -/
namespace Three.NormalRest
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive NormalPole
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma regular (w : Window v) (q : Point) (m : Data) (d k g : ℝ) :
    Fits v q (fun s=>NormalRates.regular m v (ExitLine.line s v q) (s+d) k g) := by
  have r:=size v q
  have c:=shift w q .x
  have z₀:=shift w q .z
  have u:=length w q m d g
  have v₀:=kept w q m d k g
  have j:=const v q (2*mid v)
  have e:=const v q (m.m₁*ExitColumn.wt v g .z)
  have a:=(u.mul c).add ((j.mul ((z₀.mul v₀).add e)).div (ImpulseSieve.speed v .x))
  have a₁:=a.mul (reciprocal v q)
  have a₂:=r.mul (u.add ((j.mul v₀).div (ImpulseSieve.speed v .x)))
  have t:=((const v q 2).mul r).add c
  have f:=(factor w q).sq.neg.mul ((t.mul a₁).add a₂)
  simpa only [NormalRates.regular,div_eq_mul_inv] using f

theorem rest (w : Window v) (q : Point) (m : Data) (b : Point) (d k g : ℝ) :
    Fits v q (fun s=>NormalPole.rest m v (ExitLine.line s v q) b (s+d) k g) := by
  have a:=regular w q m d k g
  have f:=factor w q
  have j:=const v q (m.m₂*ExitColumn.wt v g .x)
  have u:=const v q ((2*m.m₁+m.m₂)*ExitColumn.wt v g .x)
  have p:=(j.mul a).add (j.mul f).sq
  have n:=(u.mul a).add (u.mul f).sq
  exact (const v q (amount m v b)).mul (((const v q ((2*m.m₁+m.m₂)*mid v)).mul n).sub
    ((const v q (m.m₂*side v)).mul p))
end
end Three.NormalRest
