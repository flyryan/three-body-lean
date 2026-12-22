import LockResidue

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Local coefficients whose first two derivatives are regular. -/
omit [CharZero K] [CharZero E]

structure Two (P : LineValue.Point K E) (D : E → E) (x : E) : Prop where
  reg : x ∈ P.S
  vel : D x ∈ P.S
  acc : D (D x) ∈ P.S

namespace Two

lemma fixed (h : x ∈ P.S) (k : D x=0) (l : Law D) : Two P D x :=
  ⟨h,by rw [k];exact P.S.zero_mem,by rw [k,l.zero];exact P.S.zero_mem⟩

lemma const (P : LineValue.Point K E) (l : Law D) (c : ∀ b,D (P.i b)=0) (a : K) :
    Two P D (P.i a) := fixed (P.constant a) (c a) l

lemma time (h : Value P s a) (d : D s=1) (l : Law D) : Two P D s :=
  ⟨h.reg,by rw [d];exact P.S.one_mem,by rw [d,l.one];exact P.S.zero_mem⟩

lemma one (P : LineValue.Point K E) (l : Law D) : Two P D 1 :=
  fixed P.S.one_mem l.one l

lemma add (h : Two P D x) (k : Two P D y) (l : Law D) : Two P D (x+y) :=
  ⟨P.S.add_mem h.reg k.reg,
   by rw [l.add];exact P.S.add_mem h.vel k.vel,
   by rw [l.add,l.add];exact P.S.add_mem h.acc k.acc⟩

lemma sub (h : Two P D x) (k : Two P D y) (l : Law D) : Two P D (x-y) :=
  ⟨P.S.sub_mem h.reg k.reg,
   by rw [l.sub];exact P.S.sub_mem h.vel k.vel,
   by rw [l.sub,l.sub];exact P.S.sub_mem h.acc k.acc⟩

lemma neg (h : Two P D x) (l : Law D) : Two P D (-x) :=
  ⟨P.S.neg_mem h.reg,by rw [l.neg];exact P.S.neg_mem h.vel,
   by rw [l.neg,l.neg];exact P.S.neg_mem h.acc⟩

lemma mul (h : Two P D x) (k : Two P D y) (l : Law D) : Two P D (x*y) := by
  refine ⟨P.S.mul_mem h.reg k.reg,?_,?_⟩
  · rw [prodD l]
    exact P.S.add_mem (P.S.mul_mem h.vel k.reg) (P.S.mul_mem h.reg k.vel)
  · rw [prodD l,l.add,prodD l,prodD l]
    exact P.S.add_mem (P.S.add_mem (P.S.mul_mem h.acc k.reg) (P.S.mul_mem h.vel k.vel))
      (P.S.add_mem (P.S.mul_mem h.vel k.vel) (P.S.mul_mem h.reg k.acc))

lemma pow (h : Two P D x) (l : Law D) (n : ℕ) : Two P D (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one _ l
  | succ n ih => rw [pow_succ];exact ih.mul h l

lemma inv (h : Two P D x) (l : Law D) (v : Value P x a) (n : a≠0) : Two P D x⁻¹ := by
  have g:=LineResidue.inv l (v.ne n)
  have b:=v.unit n
  have j : D x⁻¹ ∈ P.S := by rw [g]; exact P.S.mul_mem (P.S.neg_mem h.vel) (P.S.pow_mem b 2)
  refine ⟨b,j,?_⟩
  rw [g,prodD l,l.neg, sq,prodD l]
  exact P.S.add_mem (P.S.mul_mem (P.S.neg_mem h.acc) (P.S.mul_mem b b))
    (P.S.mul_mem (P.S.neg_mem h.vel) (P.S.add_mem (P.S.mul_mem j b) (P.S.mul_mem b j)))

lemma div (h : Two P D x) (k : Two P D y) (l : Law D)
    (v : Value P y b) (n : b≠0) : Two P D (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv l v n) l

end Two

end
end Three.Locked
