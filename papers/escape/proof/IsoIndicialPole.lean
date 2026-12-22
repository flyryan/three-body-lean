import IsoIndicialRow

/-! The quadratic leading term at a pole must vanish. -/
namespace Three.IsoIndicial
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r : K} {H : E → E}
  {m : Row E} {q : Row K}


def poleExpr (m : Row E) (H : E → E) (L R : E) :=
  (m.a*(H R+R^2)+m.b*R+m.c)+(m.d*R+m.e)*L⁻¹ + m.f*(L⁻¹)^2

lemma pole_eq (m : Row E) (d : Law H) (n : L≠0) :
    m.op H L = L^2*poleExpr m H L (ratio H L) := by
  unfold Row.op poleExpr
  rw [log_second d n,show H L = ratio H L*L from (div_mul_cancel₀ _ n).symm]
  field_simp
  ring

theorem Values.pole_at (j : Values P m q) (u : Quiet P H)
    (n : L∉P.S) (v : Value P (ratio H L) r) (e : m.op H L=0) :
    q.pole r=0 := by
  have l : L≠0 := fun t => n (by rw [t];exact P.S.zero_mem)
  have y:=inverse_at_pole n
  have s:=u.small _ v.reg
  have k := (((j.a.mul (s.add (v.pow 2))).add (j.b.mul v)).add j.c).add
    (((j.d.mul v).add j.e).mul y)
  have w : Value P (poleExpr m H L (ratio H L)) (q.pole r) := by
    simpa only [poleExpr,Row.pole,zero_add,mul_zero,add_zero,zero_pow (by decide : 2≠0)] using
      k.add (j.f.mul (y.pow 2))
  rw [pole_eq m u.law l] at e
  rw [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ l)] at w
  exact w.unique P.zero

theorem Values.regular [CharZero K] [CharZero E]
    (j : Values P m q) (u : Data P H z) (e : m.op H L=0)
    (no : ∀ r : ℚ, r<0 → q.pole (r:K) ≠ 0) : L ∈ P.S := by
  by_contra n
  obtain ⟨r,d,b⟩:=u.pole n
  exact no r d (j.pole_at u.quiet n b e)
end
end Three.IsoIndicial
