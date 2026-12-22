import OpenTestFinal

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Residues can be read after subtracting a suitable exact differential.
No assertion about the order of its primitive is needed. -/

def Reads (P : LineValue.Point K E) (D : E → E) (t x : E) (a : K) : Prop :=
  ∃ h, Value P (t * (x - D h)) a

theorem Reads.cancel (e : Reads P D t x a) (T : Data P (logD D t) t)
    (l : Law D) (f : D y=x) : a=0 := by
  obtain ⟨h,v⟩:=e
  rw [←f,←l.sub,←logD] at v
  exact v.unique (T.quiet.small _ (T.detect v.reg))

omit [CharZero K] [CharZero E]

lemma Reads.add (h : Reads P D t x a) (g : Reads P D t y b) (l : Law D) :
    Reads P D t (x+y) (a+b) := by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,f⟩:=g
  refine ⟨u+v,?_⟩
  rw [l.add,add_sub_add_comm,mul_add]
  exact e.add f

lemma Reads.scale (h : Reads P D t x a) (b : K)
    (l : Law D) (n : D (P.i b)=0) : Reads P D t (P.i b*x) (b*a) := by
  obtain ⟨u,e⟩:=h
  refine ⟨P.i b*u,?_⟩
  rw [prodD l,n,zero_mul,zero_add,←mul_sub,mul_left_comm]
  exact (P.const b).mul e

lemma Reads.adjust (h : Reads P D t y a) (l : Law D)
    (f : x = y + D u) : Reads P D t x a := by
  obtain ⟨v,e⟩:=h
  exact ⟨v+u,by rw [f,l.add,add_sub_add_right_eq_sub];exact e⟩

lemma Reads.of_value (h : Value P (t*x) a) (l : Law D) : Reads P D t x a :=
  ⟨0, by rwa [l.zero,sub_zero]⟩


lemma Reads.regular (l : Law D) (v : Value P t 0) (h : x ∈ P.S) :
    Reads P D t x 0 := of_value (small_product v h) l

lemma Reads.simple (l : Law D) (n : t ≠ 0) (h : Value P x a) :
    Reads P D t (x/t) a := of_value (by rwa [mul_div_cancel₀ _ n]) l

lemma Reads.sub (h : Reads P D t x a) (g : Reads P D t y b) (l : Law D) :
    Reads P D t (x-y) (a-b) := by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,f⟩:=g
  refine ⟨u-v,?_⟩
  rw [l.sub,sub_sub_sub_comm,mul_sub]
  exact e.sub f

lemma Reads.append (h : Reads P D t x a) (g : Reads P D t y 0) (l : Law D) :
    Reads P D t (x+y) a := by simpa only [add_zero] using h.add g l

lemma Reads.split (h : Reads P D t x a) (g : Reads P D t y 0) (l : Law D)
    (e : z=x+y) : Reads P D t z a := e.symm ▸ h.append g l

end
end Three.Locked
