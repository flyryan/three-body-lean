import RatioLocalFraction

/-! Differentiating with respect to log shape kills the constant residue of every regular rational function. -/
namespace Three.RatioLocal
noncomputable section
open Polynomial RealPhase.Fibre
variable {E : Type*} [Field E] {D : E → E} {s x y a b c d : E} {G : Clock D s}


lemma at0.ne [CharZero E] (u : at0 G x a) (h : a≠0) : x≠0 :=
  fun v=>h (u.zero v)

lemma at0.div [CharZero E] (u : at0 G x a) (v : at0 G y b) (h : b≠0) :
    at0 G (x/y) (a/b) := by
  have n:=v.ne h
  obtain ⟨q,e,c,l,p⟩:=u
  obtain ⟨r,f,d,k,j⟩:=v
  refine ⟨_,_,c.mul j,mul_ne_zero l (mul_ne_zero h k),?_⟩
  rw [show x/y*(q*(y*r))=x*q*r by field_simp,show a/b*(e*(b*f))=a*e*f by field_simp]
  exact p.mul d

lemma at0.diff (u : at0 G x a) : at0 G (D x) 0 := by
  obtain ⟨q,e,c,l,p⟩:=u
  refine ⟨_,_,c.mul c,mul_ne_zero l l,?_⟩
  rw [show D x*(q*q)=D (x*q)*q-(x*q)*D q by rw [prodD G.law];ring,
    show (0:E)*(e*e)=0*e-(a*e)*0 by ring]
  exact (p.diff.mul c).sub (p.mul c.diff)

lemma at0.pow (u : at0 G x a) (n : ℕ) : at0 G (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact at0.const G G.law.one
  | succ n h => rw [pow_succ,pow_succ];exact h.mul u

lemma at0.nat (G : Clock D s) (n : ℕ) : at0 G (n:E) (n:E) := by
  induction n with
  | zero => rw [Nat.cast_zero];exact at0.const G G.law.zero
  | succ n h => rw [Nat.cast_succ];exact h.add (at0.const G G.law.one)

end
end Three.RatioLocal
