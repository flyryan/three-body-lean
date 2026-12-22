module

public import LineEven.Quadratic

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 obstruction obstruction_eq)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

lemma Near.regular (h : Near A G) : G.Regular := by
  intro t s k
  rw [Frame.H,neg_eq_zero,G.first_form] at k
  rw [Frame.L,G.first_form] at s
  have e : Falls A (obstruction (G.q0 G.B) (G.q1 G.B) (G.q2 G.B)
      (G.q0 G.C) (G.q1 G.C) (G.q2 G.C)) (obstruction 30 4 8 27 18 15) :=
    let p:=h.first
    let q:=h.second
    (((p.p.mul q.r).sub (p.r.mul q.p)).pow 2).sub
      (((p.q.mul q.r).sub (p.r.mul q.q)).mul ((p.p.mul q.q).sub (p.q.mul q.p)))
  exact e.nonzero (by decide +kernel) (obstruction_eq s k)

def l31 (s : K31) := 30+s*4+s^2*8
def h31 (s : K31) := -(27+s*18+s^2*15)
def n31 (s : K31) : List4 K31 := fun i=>h31 s*bRow i+l31 s*cRow i
def d31 (s : K31) := s*(s-17)*(s-2)

lemma Chart.regular (h : Chart G) : G.Regular := by
  obtain ⟨_,_,k⟩:=h
  exact k.regular

lemma Near.atN (h : Near A G) {t : ℝ} {s : K31} (k : Falls A t s) :
    At4 A (G.N t) (n31 s) := fun i=>
  ((h.second.test k).neg.mul (h.atB i)).add ((h.first.test k).mul (h.atC i))

end

end LineEven
