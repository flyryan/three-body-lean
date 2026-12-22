import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.CharZero.Defs

/-!
# Tangent identities in a field

A partial derivative on a subring inside a field is specified by its
graph. We need only the ring rules and uniqueness. The subring may be
proper. In particular there are no implicit assumptions about
differentiating algebraic functions or about extending a derivative to
a chosen algebraic closure.
-/

namespace Three
noncomputable section

variable {F : Type*} [Field F]

structure Jet (F : Type*) [Field F] where
  atPair : F → F → Prop
  one : atPair 1 0
  add {a b c d} : atPair a b → atPair c d → atPair (a+c) (b+d)
  neg {a b} : atPair a b → atPair (-a) (-b)
  mul {a b c d} : atPair a b → atPair c d → atPair (a*c) (b*c+a*d)
  atZero {a} : atPair 0 a → a=0

namespace Jet
variable (J : Jet F) {a b c d : F}

lemma zero : J.atPair 0 0 := by
  simpa using J.add J.one (J.neg J.one)

lemma sub (h : J.atPair a b) (k : J.atPair c d) : J.atPair (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using J.add h (J.neg k)

lemma unique (h : J.atPair a b) (k : J.atPair a d) : b=d :=
  sub_eq_zero.mp <| J.atZero (by simpa using J.sub h k)

lemma vanishes (h : J.atPair a b) (k : a=0) : b=0 :=
  J.atZero (k ▸ h)

lemma cadd (h : J.atPair a 0) (k : J.atPair c 0) : J.atPair (a+c) 0 := by
  simpa using J.add h k

lemma csub (h : J.atPair a 0) (k : J.atPair c 0) : J.atPair (a-c) 0 := by
  simpa using J.sub h k

lemma cmul (h : J.atPair a 0) (k : J.atPair c 0) : J.atPair (a*c) 0 := by
  simpa using J.mul h k

lemma left (h : J.atPair a 0) (k : J.atPair c d) : J.atPair (a*c) (a*d) := by
  simpa using J.mul h k

lemma right (h : J.atPair a b) (k : J.atPair c 0) : J.atPair (a*c) (b*c) := by
  simpa using J.mul h k

lemma sq (h : J.atPair a b) : J.atPair (a^2) (2*a*b) := by
  convert J.mul h h using 1 <;> ring

/-- Adjoin a root as a constant when its square is constant. -/
def withRoot [CharZero F] (r : F) (hr : J.atPair (r*r) 0) : Jet F where
  atPair x y := ∃ a b c d, J.atPair a b ∧ J.atPair c d ∧ x=a+c*r ∧ y=b+d*r
  one := ⟨1,0,0,0,J.one,J.zero,by ring,by ring⟩
  add := by
    rintro _ _ _ _ ⟨a,b,c,d,ha,hc,rfl,rfl⟩ ⟨e,f,g,h,he,hg,rfl,rfl⟩
    exact ⟨a+e,b+f,c+g,d+h,J.add ha he,J.add hc hg,by ring,by ring⟩
  neg := by
    rintro _ _ ⟨a,b,c,d,ha,hc,rfl,rfl⟩
    exact ⟨-a,-b,-c,-d,J.neg ha,J.neg hc,by ring,by ring⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,c,d,ha,hc,rfl,rfl⟩ ⟨e,f,g,h,he,hg,rfl,rfl⟩
    refine ⟨_,_,_,_,J.add (J.mul ha he) (J.right (J.mul hc hg) hr),
      J.add (J.mul ha hg) (J.mul hc he),?_,?_⟩ <;> ring
  atZero := by
    rintro _ ⟨a,b,c,d,ha,hc,eq,rfl⟩
    by_cases na : a=0
    · have nb := J.vanishes ha na
      rw [na,zero_add] at eq
      rcases mul_eq_zero.mp eq.symm with e|e
      · simp [J.vanishes hc e,nb]
      · simp [e,nb]
    have ds := J.vanishes (J.sub (J.sq ha) (J.right (J.sq hc) hr))
      (by linear_combination -(a-c*r)*eq)
    apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by norm_num) na)
    linear_combination ds-2*d*r*eq

lemma keep [CharZero F] {r : F} (hr : J.atPair (r*r) 0) (ha : J.atPair a b) :
    (J.withRoot r hr).atPair a b :=
  ⟨a,b,0,0,ha,J.zero,by ring,by ring⟩

lemma root [CharZero F] {r : F} (hr : J.atPair (r*r) 0) :
    (J.withRoot r hr).atPair r 0 :=
  ⟨0,0,1,0,J.zero,J.one,by ring,by ring⟩

/-- Close a partial derivative graph under quotients. -/
def fractions : Jet F where
  atPair x y := ∃ a b c d, J.atPair a b ∧ J.atPair c d ∧ c ≠ 0 ∧ x*c=a ∧ y*c+x*d=b
  one := ⟨1,0,1,0,J.one,J.one,one_ne_zero,by ring,by ring⟩
  neg := by
    rintro _ _ ⟨a,b,c,d,ha,hc,nc,xa,xb⟩
    exact ⟨-a,-b,c,d,J.neg ha,hc,nc,by linear_combination -xa,by linear_combination -xb⟩
  add := by
    rintro x y z w ⟨a,b,c,d,ha,hc,nc,xa,xb⟩ ⟨e,f,g,h,he,hg,ng,ze,zf⟩
    refine ⟨_,_,_,_,J.add (J.mul ha hg) (J.mul he hc), J.mul hc hg, mul_ne_zero nc ng,?_,?_⟩
    · linear_combination g*xa+c*ze
    · linear_combination h*xa+g*xb+d*ze+c*zf
  mul := by
    rintro x y z w ⟨a,b,c,d,ha,hc,nc,xa,xb⟩ ⟨e,f,g,h,he,hg,ng,ze,zf⟩
    refine ⟨_,_,_,_,J.mul ha he,J.mul hc hg,mul_ne_zero nc ng,?_,?_⟩
    · linear_combination z*g*xa+a*ze
    · linear_combination (w*g+z*h)*xa+z*g*xb+b*ze+a*zf
  atZero := by
    rintro y ⟨a,b,c,d,ha,_,nc,xa,xb⟩
    have e := J.vanishes ha (by simpa using xa.symm)
    exact (mul_eq_zero.mp (show y*c=0 by simpa [e] using xb)).resolve_right nc

lemma intoFrac (ha : J.atPair a b) : J.fractions.atPair a b :=
  ⟨a,b,1,0,ha,J.one,one_ne_zero,by ring,by ring⟩

lemma quot (ha : J.atPair a b) (hc : J.atPair c d) (nc : c ≠ 0) :
    J.fractions.atPair (a/c) ((b*c-a*d)/c^2) := by
  exact ⟨a,b,c,d,ha,hc,nc,div_mul_cancel₀ _ nc,by field_simp;ring⟩

lemma cinv (ha : J.atPair a 0) : J.fractions.atPair a⁻¹ 0 := by
  by_cases h : a=0
  · simpa [h] using J.fractions.zero
  · simpa using J.quot J.one ha h

end Jet
end
end Three
