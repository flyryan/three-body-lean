module

public import LineSite.Quadratic

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


/-- The 2 by 2 Bézout determinant for two quadratic polynomials.
Only the coefficients are reduced, so the common zero need not be finite at the place. -/
def obstruction {R : Type} [CommRing R] (a b c d e f : R) :=
  (a*f-c*d)^2-(b*f-c*e)*(a*e-b*d)

theorem obstruction_eq {a b c d e f t : ℝ} (p : a+t*b+t^2*c=0) (q : d+t*e+t^2*f=0) :
    obstruction a b c d e f=0 := by
  rw [show a= -t*b-t^2*c by linarith,show d= -t*e-t^2*f by linarith]
  unfold obstruction
  ring

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}


lemma Near.regular (h : Near A G) : G.Regular := by
  intro t s k
  rw [Frame.H,neg_eq_zero,G.first_form] at k
  rw [Frame.L,G.first_form] at s
  have e : Falls A (obstruction (G.q0 G.B) (G.q1 G.B) (G.q2 G.B)
      (G.q0 G.C) (G.q1 G.C) (G.q2 G.C)) (obstruction 12 6 13 17 23 28) :=
    let p:=h.first
    let q:=h.second
    (((p.p.mul q.r).sub (p.r.mul q.p)).pow 2).sub
      (((p.q.mul q.r).sub (p.r.mul q.q)).mul ((p.p.mul q.q).sub (p.q.mul q.p)))
  exact e.nonzero (by decide +kernel) (obstruction_eq s k)

def l31 (s : K31) := 12+s*6+s^2*13
def h31 (s : K31) := -(17+s*23+s^2*28)
def n31 (s : K31) : List4 K31 := fun i=>h31 s*bRow i+l31 s*cRow i
def d31 (s : K31) := s*(s-2)*(s-4)

lemma Chart.regular (h : Chart G) : G.Regular := by
  obtain ⟨_,_,k⟩:=h
  exact k.regular

lemma Near.atN (h : Near A G) {t : ℝ} {s : K31} (k : Falls A t s) :
    At4 A (G.N t) (n31 s) := fun i=>
  ((h.second.test k).neg.mul (h.atB i)).add ((h.first.test k).mul (h.atC i))

end

end LineSite
