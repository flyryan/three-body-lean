import PhaseLiftAxes

/-! Polynomial tests in the twelve relative coordinates. Only the fixed-base alternative uses a directed length. -/
namespace Three.PhaseLift
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {F G : Snapshot → ℝ} {D W : Snapshot → V ℝ}

def speed (m : Data) (t : Edge) (j : Bool) (r : Snapshot) :=
  (1/2:ℝ)*(mu m t j*(axis t j r.2.pair ⋆₃ axis t j r.2.pair)+
    mu m t (!j)*(axis t (!j) r.2.pair ⋆₃ axis t (!j) r.2.pair))

lemma speed_poly (m : Data) (t : Edge) (j : Bool) : Poly (speed m t j) :=
  (Poly.const (1/2)).mul (((Poly.const (mu m t j)).mul ((velocity t j).dot (velocity t j))).add
    ((Poly.const (mu m t (!j))).mul ((velocity t (!j)).dot (velocity t (!j)))))

lemma speed_eq (w : twin m t=Jacobi.opposite m (Axial.right t))
    (j : Bool) (a : m.Centered r.2) : speed m t j r=m.kinetic r.2 := by
  rw [speed,←PhaseKinetic.kinetic w a]
  ring

def baseSquare (t : Edge) (r : Snapshot) := B t r.1.pair ⋆₃ B t r.1.pair
def sumSquare (t : Edge) (r : Snapshot) := baseSquare t r+Axial.H t r.1.pair ⋆₃ Axial.H t r.1.pair
def orientedLength (t : Edge) (e : V ℝ) (r : Snapshot) := e ⋆₃ B t r.1.pair

lemma base_poly (t : Edge) : Poly (baseSquare t) :=
  (location t false).dot (location t false)
lemma sum_poly (t : Edge) : Poly (sumSquare t) :=
  (base_poly t).add ((location t true).dot (location t true))
lemma length_poly (t : Edge) (e : V ℝ) : Poly (orientedLength t e) :=
  (Vec.const e).dot (location t false)

def signed (c d k x R : ℝ) := (k*x-c)^2*R-d^2*x^2
def paired (c d k A R : ℝ) := (k^2*A*R-c^2*R-d^2*A)^2-4*c^2*d^2*A*R

def law (m : Data) (h : ℝ) (t : Edge) (j : Bool) (e : V ℝ) (r : Snapshot) :=
  let c:=core m t
  let d:=flank m t
  let k:=speed m t j r-h
  if j then paired c d k (baseSquare t r) (sumSquare t r)
  else signed c d k (orientedLength t e r) (sumSquare t r)

theorem polynomial (m : Data) (h : ℝ) (t : Edge) (j : Bool) (e : V ℝ) :
    Poly (law m h t j e) := by
  have k:=(speed_poly m t j).sub (Poly.const h)
  have a:=base_poly t
  have y:=length_poly t e
  have z:=sum_poly t
  have c:=Poly.const (core m t)
  have d:=Poly.const (flank m t)
  cases j
  · exact ((((k.mul y).sub c).sq).mul z).sub (d.sq.mul y.sq)
  exact (((((k.sq.mul a).mul z).sub (c.sq.mul z)).sub (d.sq.mul a)).sq).sub
    (((((Poly.const 4).mul c.sq).mul d.sq).mul a).mul z)

end
end Three.PhaseLift
