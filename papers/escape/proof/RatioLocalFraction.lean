import RatioLocalPolynomial

/-! Clearing denominators without assuming any particular orbit approaches a pole. -/
namespace Three.RatioLocal
noncomputable section
open Polynomial RealPhase.Fibre
variable {E : Type*} [Field E] {D : E → E} {s x y a b c d : E} {G : Clock D s}


def at0 (G : Clock D s) (x a : E) :=
  ∃ q b,regular G q b ∧ b≠0 ∧ regular G (x*q) (a*b)

lemma regular.localize (p : regular G x a) : at0 G x a := by
  refine ⟨_,_,regular.const G.law.one,one_ne_zero,?_⟩
  rwa [mul_one,mul_one]

lemma at0.const (G : Clock D s) (h : D a=0) : at0 G a a :=
  (regular.const h).localize

lemma at0.origin (G : Clock D s) : at0 G s 0 := (regular.scale G).localize

lemma at0.add (u : at0 G x a) (v : at0 G y b) : at0 G (x+y) (a+b) := by
  obtain ⟨q,e,c,l,p⟩:=u
  obtain ⟨r,f,d,k,h⟩:=v
  refine ⟨_,_,c.mul d,mul_ne_zero l k,?_⟩
  rw [show (x+y)*(q*r)=x*q*r+y*r*q by ring,show (a+b)*(e*f)=a*e*f+b*f*e by ring]
  exact (p.mul d).add (h.mul c)

lemma at0.sub (u : at0 G x a) (v : at0 G y b) : at0 G (x-y) (a-b) := by
  obtain ⟨q,e,c,l,p⟩:=u
  obtain ⟨r,f,d,k,h⟩:=v
  refine ⟨_,_,c.mul d,mul_ne_zero l k,?_⟩
  rw [show (x-y)*(q*r)=x*q*r-y*r*q by ring,show (a-b)*(e*f)=a*e*f-b*f*e by ring]
  exact (p.mul d).sub (h.mul c)

lemma at0.mul (u : at0 G x a) (v : at0 G y b) : at0 G (x*y) (a*b) := by
  obtain ⟨q,e,c,l,p⟩:=u
  obtain ⟨r,f,d,k,h⟩:=v
  refine ⟨_,_,c.mul d,mul_ne_zero l k,?_⟩
  rw [mul_mul_mul_comm x y,mul_mul_mul_comm a b]
  exact p.mul h

lemma at0.zero [CharZero E] (u : at0 G x a) (z : x=0) : a=0 := by
  obtain ⟨q,e,_,l,p⟩:=u
  exact (mul_eq_zero.mp (p.zero (by rw [z,zero_mul]))).resolve_right l

end
end Three.RatioLocal
