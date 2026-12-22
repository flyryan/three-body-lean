import ExitBranchFinal

/-! Values and first inverse-time coefficients at one point. -/
namespace Three.ExitSeries
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


structure Term (P : LineValue.Point K E) (s x : E) (a b : K) : Prop where
  value : Value P x a
  next : Value P (s*(x-P.i a)) b

lemma const (P : LineValue.Point K E) (s : E) (a : K) : Term P s (P.i a) a 0 := by
  refine ⟨P.const _,?_⟩
  rw [sub_self,mul_zero]
  exact P.zero

lemma one (P : LineValue.Point K E) (s : E) : Term P s 1 1 0 := by
  simpa only [map_one] using const P s 1

lemma zero (P : LineValue.Point K E) (s : E) : Term P s 0 0 0 := by
  simpa only [map_zero] using const P s 0

lemma Term.add (u : Term P s x a b) (v : Term P s y c d) :
    Term P s (x+y) (a+c) (b+d) := by
  refine ⟨u.value.add v.value,?_⟩
  rw [map_add,show x+y-(P.i a+P.i c)=(x-P.i a)+(y-P.i c) by ring,mul_add]
  exact u.next.add v.next

lemma Term.sub (u : Term P s x a b) (v : Term P s y c d) :
    Term P s (x-y) (a-c) (b-d) := by
  refine ⟨u.value.sub v.value,?_⟩
  rw [map_sub,show x-y-(P.i a-P.i c)=(x-P.i a)-(y-P.i c) by ring,mul_sub]
  exact u.next.sub v.next

lemma Term.mul (u : Term P s x a b) (v : Term P s y c d) :
    Term P s (x*y) (a*c) (b*c+a*d) := by
  refine ⟨u.value.mul v.value,?_⟩
  rw [map_mul,show s*(x*y-P.i a*P.i c)=s*(x-P.i a)*y+P.i a*(s*(y-P.i c)) by ring]
  exact (u.next.mul v.value).add ((P.const a).mul v.next)

lemma Term.scale (u : Term P s x a b) (c : K) : Term P s (P.i c*x) (c*a) (c*b) := by
  simpa only [zero_mul,zero_add] using (const P s c).mul u

end
end Three.ExitSeries
