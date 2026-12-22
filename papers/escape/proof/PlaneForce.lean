import PlaneTransverse

/-! Scaled lower term of the energy-chart derivative. Positive
force coefficients below enter the acceleration with a minus sign. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {E K : Type*} [Field E] [Field K]
  (Q : Body E) (q : Coordinates E)

def attract (i) := Q.κ i*Q.ξ i/(Q.ρ i)^3
def reflect (i) := Q.κ i*Q.η i/(Q.ρ i)^3
def fx := tri fun i => Q.a i*Q.attract i
def fr := tri fun i => Q.b i*Q.attract i
def fy := tri fun i => Q.a i*Q.reflect i
def fd := tri fun i => Q.b i*Q.reflect i
def speed := 2*(Q.h+Q.potential)
def bend := Q.fr-q.z*Q.fx
def rate := q.t*Q.fx+q.c*Q.bend q

def lower (v : E) := -(Q.speed*q.c)*q.pd v+q.c*q.t*Q.bend q*q.pt v+
    q.t*(Q.speed-q.d*Q.bend q)*q.ps v-q.t*Q.bend q*q.pz v

lemma lowerLaw : Law (Q.lower q) :=
  ((((q.deriv 1).scale (-(Q.speed*q.c))).plus
    ((q.deriv 2).scale (q.c*q.t*Q.bend q))).plus
    ((q.deriv 3).scale (q.t*(Q.speed-q.d*Q.bend q)))).minus
    ((q.deriv 4).scale (q.t*Q.bend q))

variable {Q}
lemma Good.power (g : Q.Good) (i) :
    Q.κ i/Q.ρ i=Q.attract i*Q.η i := by
  unfold attract
  have r : Q.ρ i^2=Q.ξ i*Q.η i := by rw [pow_two,←Body.q,g.sq]
  field_simp [g.nr i]
  linear_combination Q.κ i*r

lemma Good.balance (g : Q.Good) :
    Q.y*Q.fx+Q.d*Q.fr=Q.potential ∧ Q.x*Q.fy+Q.r*Q.fd=Q.potential := by
  have a : Q.potential=tri fun i => Q.attract i*Q.η i := by
    unfold potential;rw [funext g.power]
  rw [a]
  constructor
  · unfold fx fr tri η;ring
  · unfold fy fd tri attract reflect ξ η;ring

def stroke (Q : Body E) (q : Coordinates E) (i) (n g : E) := Q.attract i*
    (n*(Q.a i*q.t+Q.m q.z i*q.c)*g+q.t*Q.m q.z i*q.pz g-
      q.c*Q.m q.z i*q.t*q.pt g-q.t*(2*Q.η i-Q.m q.z i*q.d)*q.ps g+
      2*Q.η i*q.c*q.pd g)

lemma Good.resolve (h : Q.Good) (n g : E) :
    n*Q.rate q*g-Q.lower q g=2*Q.h*(q.c*q.pd g-q.t*q.ps g)+
      tri fun i => Q.stroke q i n g := by
  have a : Q.potential=tri fun i => Q.attract i*Q.η i := by
    unfold potential;rw [funext h.power]
  unfold lower rate bend speed
  rw [a]
  simp only [fx,fr,tri,stroke,m]
  ring

namespace PlanarChart
variable {q} {S : Subring K} {P : Body K} {φ : K[X] →+* E} (h : P.PlanarChart S φ q)
include h

lemma stroke_eq (i : Fin 3) (n g : E) :
    let W := P.map (φ.comp C)
    W.stroke q i n g=W.κ i*(q.jet n g).force (W.a i) (W.b i)/(W.ρ i)^3 := by
  simp only [stroke,attract,Top.force,Top.inner,Top.x,Top.y,Top.l,Top.m,m,
    Coordinates.jet,ξ,η,map,Function.comp_apply,RingHom.comp_apply,h.x,h.r,h.y,h.d]
  ring

end PlanarChart
end
end Three.ZPlane.Body
