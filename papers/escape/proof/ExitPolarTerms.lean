import ExitPolarQuiet

/-! The numerator of the part even under simultaneous reversal. -/
namespace Three.ExitPolar
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitAlphabet ExitHermite ExitPair ExitTrace ExitExtra
variable {A B : Type} [CommRing A] [CommRing B]
  {E : Type} [Field E] {s r z : E} {a b h c q u v x y w : E} {d : E → E} {e f : Edge}


def binary (a b h c q u v x y w t : E) :=
  (w*t*(t+h)+v*(c*t+q*a)+u*(c*(t+h)-q*b))*size a b h t -
  crossTerm a b h c q t*((t*u-x)*radius b (t+h)+((t+h)*v-y)*radius a t)

def shard (a b c q u x t p : E) :=
    a*(x-u*t)*(b*c+q*p)+(-u*a^2-x*t)*(b*q-c*p)

set_option maxHeartbeats 450000 in
lemma pieces (a b h c q u v x y w t : E) :
    shard a b c q u x t (t+h)*radius b (t+h) +
    shard b a c (-q) v y (t+h) t*radius a t + w*t*(t+h)*size a b h t =
      binary a b h c q u v x y w t := by
  unfold binary size radius crossTerm shard
  ring

def poles (t r : E) : Fin 4 → E := ![r⁻¹,1-t/r,r⁻¹^3,t*r⁻¹^3]

lemma from_input (k : ℝ →+* E) (s : E) (r : Edge → E) (a : Edge → ℝ) (e : Edge) :
    slots (input k s r a) e = poles (s+k (a e)) (r e) := by
  funext j
  fin_cases j <;> rfl

end
end Three.ExitPolar
