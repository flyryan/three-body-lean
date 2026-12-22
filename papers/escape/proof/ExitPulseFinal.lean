import ExitPulseSingle

/-! A tilted inverse-cube force forces a logarithmic term in its second primitive. -/
namespace Three.ExitPulse
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


/-- One scalar component of a free-line Newtonian force. -/
def hit (D : E → E) (s r u v y : E) := r^3*D (D y)=u*s+v

omit [CharZero K] [CharZero E] in
lemma moment (l : Law D) (d : D s=1) (q : hit D s r u v x) :
    admits D r (s*(u*s+v)) := by
  refine ⟨s*D x-x,?_⟩
  rw [l.sub,prodD l,d,one_mul]
  unfold hit at q
  linear_combination s*q

theorem single (t : Charts i D s) (q : r^2=normSq s (i a) (i b))
    (p : hit D s r (i c) (i d) x) : c=0 :=
  obstruction t q (moment t.law t.step p)

theorem finite [IsAlgClosed K] (m : Param i s j) (h : FiniteDimensional j.fieldRange E)
    (l : Law D) (e : D s=1) (f : ∀ k,D (i k)=0) (q : r^2=normSq s (i a) (i b))
    (p : hit D s r (i c) (i d) x) : c=0 :=
  single (LinePlaces.charts m h l e f) q p

end
end Three.ExitPulse
