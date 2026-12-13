module

public import ThreeBody.RaySpeed
public import ThreeBody.RayFocus

/-! # Cancellation in the matched transverse equations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Match
variable (D : Match M h T S P Q)

def delta (D : Match M h T S P Q) (t : ℝ) :=
  eta P T (D.sync t)*Q.p t*Y Q S t - P.p (D.sync t)*Y P T (D.sync t)*eta Q S t

def multiplier (D : Match M h T S P Q) (t : ℝ) :=
  Q.rate t * ((P.v (D.sync t)*(Q.p t/P.p (D.sync t))+Q.v t)/2 +
    2*A M (Q.x t)*Q.p t/J M (Q.x t)+W M (Q.x t)*Q.p t/(P.p (D.sync t))^2 +
    correction M P T (D.sync t)*(Q.p t/P.p (D.sync t))+correction M Q S t)

lemma sync_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun u => f (D.sync u)) (Icc 0 S) :=
  hf.comp D.continuous fun _ h => D.domain _ h

lemma delta_cont : ContinuousOn D.delta (Icc 0 S) :=
  (((D.sync_cont D.first.eta_cont).mul D.second.pc).mul D.second.Y_cont).sub
    (((D.sync_cont D.first.pc).mul (D.sync_cont D.first.Y_cont)).mul D.second.eta_cont)

lemma mult_cont : ContinuousOn D.multiplier (Icc 0 S) := by
  have hp := D.sync_cont D.first.pc
  have hr := D.second.pc.div hp (fun _ he => (D.speed he).ne')
  have hv := ((D.sync_cont D.first.radial).mul hr).add D.second.radial
  have ha := ((D.second.Ac.const_mul 2).mul D.second.pc).div D.second.Jc (fun _ _ =>
    (J_pos _ _).ne')
  have hw := (D.second.Wc.mul D.second.pc).div (hp.pow 2) (fun _ he =>
    (sq_pos_of_pos (D.speed he)).ne')
  exact D.second.clock.mul (((((hv.div_const 2).add ha).add hw).add
    ((D.sync_cont D.first.correction_cont).mul hr)).add D.second.correction_cont)

set_option maxHeartbeats 1400000 in
lemma delta_formula (M : Masses) (r x p v y a d q w z b e : ℝ) (hp : 0 < p) :
    let l := q/p
    ((r*l*(drift M x p v*a + restoring M x p*y+d*a))*q +
        a*(r*(W M x+w*q/2)))*z + a*q*(r*(-b+e*z)) -
    (((r*l*(W M x+v*p/2))*y + p*(r*l*(-a+d*y)))*b +
       p*y*(r*(drift M x q w*b+restoring M x q*z+e*b))) =
    r*((v*l+w)/2+2*A M x*q/J M x + W M x*q/p^2 + d*l + e) * (a*q*z-p*y*b) +
      r*((1-l^2)*(W M x*a-B M x*p*y)*z) := by
  have hj := J_pos M x
  simp only [drift,restoring]
  field_simp
  ring

end Match

end ThreeBody.Release.Cut
