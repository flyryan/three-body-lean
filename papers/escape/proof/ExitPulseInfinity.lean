import ShapeRankFinal

/-! The residue of the Euler derivative is zero if its square has a value. -/
namespace Three.ExitPulse
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


/-- A primitive relative to one distinguished radical. -/
def admits (D : E → E) (r u : E) : Prop := ∃ y, r^3*D y=u

/-- The squared length of a free relative line, normalized to unit leading term. -/
def normSq (s a b : E) := (s+a)^2 + b

omit [CharZero K] [CharZero E] in
lemma of_square (h : x^2∈P.S) : x∈P.S := by
  by_contra q
  have n : x≠0:=fun e=>q (e.symm ▸ P.S.zero_mem)
  have w:=P.S.mul_mem h (inverse_at_pole q).reg
  rw [sq,mul_assoc,mul_inv_cancel₀ n,mul_one] at w
  exact q w

lemma no_residue (u : Data P H z) (h : Value P ((H x)^2) a) : a=0 := by
  have e:=u.quiet.small x (u.detect (of_square h.reg))
  simpa only [zero_pow (by decide : 2≠0)] using h.unique (e.pow 2)

omit [CharZero K] [CharZero E] in
lemma at_infinity (n : s≠0) (u : Value P s⁻¹ 0)
    (q : r^2=normSq s (P.i a) (P.i b)) : Value P ((r/s)^2) 1 := by
  have v:=((P.one.add ((P.const a).mul u)).pow 2).add ((P.const b).mul (u.pow 2))
  have e : (r/s)^2=(1+P.i a*s⁻¹)^2+P.i b*(s⁻¹)^2 := by
    rw [div_pow,q,normSq]
    field_simp
  rw [e]
  simpa using v

end
end Three.ExitPulse
