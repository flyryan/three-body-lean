import DoublePair

/-! Three planar probes, indexed by the independent changes of inverse
height. Longitudinal components close the three edges. -/
namespace Three.DoubleLateral
noncomputable section
open RealPhase ExitPlane ExitCycle ExitSpinPlane ExitLine ExitTiltLine ExitImpulse ExitAngle
open ExitTiltTesters ExitTiltSingle ExitSpinWeights ExitWave ExitTiltEntry
open ImpulseSieve hiding area
variable {m : Data} {v w : Point} {T L : Edge → ℝ}

def move (m : Data) (v : Point) (T L : Edge → ℝ) :=
  pair v T (fun i => -(alt m v i)^2*L i)

theorem choose (p : Scalene v) (m : Data) (L : Edge → ℝ) :
    ∃ T, tri (move m v T L)=0 := companion p _

def change (m : Data) (v w : Point) (T L : Edge → ℝ) (i : Edge) :=
  let a := alt m v i
  let t := center v w i
  let z := (size v w i)⁻¹^3
  ((a^3*L i-t*T i)*z) • cyc v i +
    (L i*tilt v w i+(-T i*a^2-t*(a^3*L i))/a*z) • J v i

lemma scalar (a t z w u k d r y : ℝ) (h : a≠0) :
    u*(z*(-(t*y)-r)*d)+(-a^2*k)*
      (w*((a^2)⁻¹*(d*r/a-2*r*(a⁻¹*d)))+(z*(t*r-a^2*y))*(a⁻¹*d)) =
      (a^3*k-t*u)*z*(d*y)+(k*w+(-u*a^2-t*(a^3*k))/a*z)*(d*r/a) := by
  field_simp
  ring

lemma dual (p : Scalene v) (a : ExitTiltLine.Frame m v w)
    (T L : Edge → ℝ) (Y : Point) (i : Edge) :
    move m v T L i ⋆₃ direct i (diff v w i Y) = change m v w T L i ⋆₃ cyc Y i := by
  rw [move,pair,add_dot,mul_dot,mul_dot,first p a,second p a,change]
  rw [add_dot,mul_dot,mul_dot,ExitTiltLine.scalar p,lateral_scalar p a]
  exact scalar _ _ _ _ _ _ _ _ _ (live p m i)

def directed (m : Data) (v w : Point) (T L : Edge → ℝ) (i j : Edge) :=
  change m v w T L i ⋆₃ vec m v w j

theorem sum (p : Scalene v) (a : ExitTiltLine.Frame m v w)
    (t : tri (move m v T L)=0) (g : ℝ) :
    probe m (move m v T L) (-(DU m v g w (ExitImpulse.U m v g w))) =
      tri fun i => tri fun j => kernel m v g i j*directed m v w T L i j := by
  rw [ExitImpulse.value,←undo,map_neg,ExitCycle.dual m v g t]
  have h (i : Edge) :
      -(ExitCycle.mass m i * ExitColumn.wt v g i *
        (move m v T L i ⋆₃ direct i (diff v w i (ExitImpulse.U m v g w)))) =
      tri fun j => kernel m v g i j*directed m v w T L i j := by
    rw [dual p a,impulse p a,edge_sum]
    simp only [tri,dot_add,dot_mul,kernel,directed]
    ring
  rw [tri,tri,←h,←h,←h]
  ring

def side {A : Type} [CommRing A] (a b c q u k : A) (p r : Fin 4 → A) :=
  ExitPolar.side a b c q u (a^3*k) p r + a*k*p 1*(b*q*r 0+c*r 1)

lemma scalar_side (a b c q u k t R s Z : ℝ) (h : a≠0) (g : b≠0) :
    a*b*((a^3*k-t*u)*R⁻¹^3*(Z⁻¹*c+((1-s/Z)/b)*(-q))+
      (k*(1-t/R)+(-u*a^2-t*(a^3*k))/a*R⁻¹^3)*(Z⁻¹*q+((1-s/Z)/b)*c)) =
    side a b c q u k (ExitPolar.poles t R) (ExitPolar.poles s Z) := by
  rw [side,← ExitTiltEntry.scalar_side _ _ _ _ _ _ _ _ _ _ h g]
  change _ = _ + a*k*(1-t/R)*(b*q*Z⁻¹+c*(1-s/Z))
  generalize 1-t/R=x
  generalize 1-s/Z=y
  field_simp
  ring

lemma entry (p : Scalene v) (m : Data) (w : Point) (T L : Edge → ℝ) (i j : Edge) :
    alt m v i*alt m v j*directed m v w T L i j =
      side (alt m v i) (alt m v j) (dot v i j) (area v i j) (T i) (L i)
        (basis v w i) (basis v w j) := by
  simp only [directed,change,mul_dot,add_dot,vec,dot_add,dot_mul,ExitSpinPlane.side,turned p]
  convert! scalar_side (alt m v i) (alt m v j) (dot v i j) (area v i j) (T i) (L i)
    (center v w i) (size v w i) (center v w j) (size v w j) (live p m i) (live p m j)
    using 1
  unfold dot area tilt
  ring

end
end Three.DoubleLateral
