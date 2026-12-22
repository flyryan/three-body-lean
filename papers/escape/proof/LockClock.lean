import LockFirst

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Use one place over each constant. The choice of sign of the
radical over the real pole will never matter. -/

structure Clock (i : K →+* E) (D : E → E) (s r : E) : Prop where
  charts : Charts i D s
  rad : r^2=s^2+1

namespace Clock

variable {i : K →+* E} (L : Clock i D s r)
include L

omit [CharZero K] in
lemma nz : r≠0 := by
  intro e
  have u:=L.rad
  have j:=L.charts
  rw [e,zero_pow (by decide : 2≠0)] at u
  have h:=congrArg D u
  rw [j.law.zero,j.law.add,sq, prodD j.law,j.step,j.law.one] at h
  exact j.nonzero (by linear_combination -h/2)

omit [CharZero K] in
lemma vel : D r=s/r := by
  have j:=L.charts
  have h:=congrArg D L.rad
  rw [j.law.add,sq,sq,prodD j.law,prodD j.law,j.step,j.law.one] at h
  apply (eq_div_iff L.nz).mpr
  linear_combination h/2

omit [CharZero K] [CharZero E] in
lemma point (a : K) :
    ∃ (P : LineValue.Point K E) (d : K), P.i=i ∧ Data P (logD D (s-i a)) (s-i a) ∧
    Value P s a ∧ Value P r d ∧ d^2=a^2+1 := by
  obtain ⟨P,e,U⟩:=L.charts.place a
  have v:=U.vanish
  rw [←e] at v
  have g : Value P s a := by simpa using (v.add (P.const a))
  have k : Value P (r^2) (a^2+1) := L.rad.symm ▸ ((g.pow 2).add P.one)
  obtain ⟨d,h⟩:=U.full _ (ExitPulse.of_square k.reg)
  exact ⟨P,d,e,U,g,h,(h.pow 2).unique k⟩

variable {h p q u v A W C Z : K}

omit [CharZero K] in
lemma branch (j : a^2= -1) :
    ∃ (P : LineValue.Point K E), P.i=i ∧ Data P (logD D (s-i a)) (s-i a) ∧
      Branch P D s r a := by
  obtain ⟨P,d,e,U,x,y,b⟩:=L.point a
  rw [j,neg_add_cancel] at b
  have c:=L.charts
  have n : d=0 := by by_contra u; exact pow_ne_zero 2 u b
  exact ⟨P,e,U,c.law,by rw [e]; exact c.fixed,c.step,x,j,L.rad,L.nz,L.vel,n ▸ y⟩

lemma residue (j : a^2= -1) (nh : h^2+1≠0) (fw : W≠0)
    (e : D x=body s r (i h) (i p) (i q) (i u) (i v) (i A) (i W) (i C) (i Z)) :
    8*h*(q*v)*a + line (1-h^2) h (p*u) (q*v) (p*v+q*u)=0 := by
  have n : a-h≠0 := sub_ne_zero.mpr (by rintro rfl; exact nh (by rw [j,neg_add_cancel]))
  obtain ⟨P,b,U,B⟩:=L.branch j
  have z:=B.read h p q u v A W C Z n
  rw [b] at z
  have t:= (mul_eq_zero.mp (z.cancel U B.law e)).resolve_left fw
  have y : a+a≠0 := by rw [←two_mul];exact mul_ne_zero (by norm_num) B.pos
  exact (div_eq_zero_iff.mp t).resolve_right y

lemma first [IsAlgClosed K] (nh : h^2+1≠0) (fh : h≠0) (fv : v≠0) (fw : W≠0)
    (e : D x=body s r (i h) (i p) (i q) (i u) (i v) (i A) (i W) (i C) (i Z)) :
    q=0 ∧ p*((1-h^2)*u-2*h*v)=0 := by
  obtain ⟨j,f⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) zero_lt_two
  have m : j≠0 := by rintro rfl; simp at f
  have g:=L.residue f nh fw e
  have k:=L.residue (show (-j)^2= -1 by rw [neg_sq,f]) nh fw e
  have r : q=0 := by
    apply (mul_eq_zero.mp (show 16*h*v*j*q=0 by linear_combination g-k)).resolve_left
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) fh) fv) m
  refine ⟨r,?_⟩
  rw [r,line] at g
  linear_combination g

end Clock

end
end Three.Locked
