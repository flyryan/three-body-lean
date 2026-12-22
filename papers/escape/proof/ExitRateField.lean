import ExitForceFinal

/-! Quantities fixed by every variation at fixed time and fixed time constants. -/
namespace Three.ExitRate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitForce 
variable {E : Type} [Field E] [CharZero E] {s x y z r u v w a b c d : E} {D W : E → E} {k : ℝ →+* E}


def variation (D : E → E) (s : E) (W : E → E) :=
  Law W ∧ (∀ x,D x=0 → W x=0) ∧ W s=0

def rigid (D : E → E) (s x : E) := ∀ W,variation D s W → W x=0

omit [CharZero E] in
lemma constants (s : E) (p : D x=0) : rigid D s x := fun _ h=>h.2.1 _ p

omit [CharZero E] in
lemma time (D : E → E) (s : E) : rigid D s s := fun _ q=>q.2.2

omit [CharZero E] in
lemma rigid.add (p : rigid D s x) (q : rigid D s y) : rigid D s (x+y) := by
  intro W w
  rw [w.1.add,p _ w,q _ w,zero_add]

omit [CharZero E] in
lemma rigid.sub (p : rigid D s x) (q : rigid D s y) : rigid D s (x-y) := by
  intro W w
  rw [w.1.sub,p _ w,q _ w,sub_zero]

omit [CharZero E] in
lemma rigid.mul (p : rigid D s x) (q : rigid D s y) : rigid D s (x*y) := by
  intro W w
  rw [prodD w.1,p _ w,q _ w,zero_mul,mul_zero,add_zero]

omit [CharZero E] in
lemma rigid.div (p : rigid D s x) (q : rigid D s y) (h : y≠0) : rigid D s (x/y) := by
  rw [div_eq_mul_inv]
  apply p.mul
  intro W w
  rw [LineResidue.inv w.1 h,q _ w,neg_zero,zero_mul]

omit [CharZero E] in
lemma variation.commute (l : Law D) (t : D s=1) (w : variation D s W) :
    variation D s (bracket D W) := by
  refine ⟨law_bracket l w.1,?_,?_⟩
  · intro y q
    rw [bracket,q,w.2.1 _ q,w.1.zero,l.zero,sub_zero]
  rw [bracket,w.2.2,t,w.1.one,l.zero,sub_zero]

omit [CharZero E] in
lemma rigid.derivative (l : Law D) (t : D s=1) (p : rigid D s x) :
    rigid D s (D x) := by
  intro W w
  have g:=p _ (w.commute l t)
  rw [bracket,p _ w,l.zero,zero_sub,neg_eq_zero] at g
  exact g

lemma rigid.sqrt (p : rigid D s (x^2)) (h : x≠0) : rigid D s x := by
  intro W w
  have g:=p _ w
  rw [sq,prodD w.1] at g
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h)
  linear_combination g

end
end Three.ExitRate
