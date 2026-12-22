import LineBinaryRegular

/-! The only possible values of the logarithmic gap order and of the scaled velocity. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}


theorem orders (u : Data P H z) (b : Scale H (-1) A L r C f)
    (t : Value P r q) (j : Value P C (-d)) (k : Value P f 0) (n : d≠0) :
    (q=0 ∧ Value P L (2*d)) ∨ (q = -3 ∧ Value P L (d/2)) := by
  obtain ⟨x,v⟩ := u.full L (regular u b t j k)
  have w := (u.quiet.small L v.reg).add (P.one.neg.mul v)
  have h := b.second
  rw [b.factor] at h
  rw [h] at w
  have s := w.unique (((two P).mul j).sub (t.mul v))
  have e := (((t.mul (t.add P.one)).sub (u.quiet.small r t.reg)).mul v)
  rw [b.eliminate u.law] at e
  have a := e.unique ((j.mul t).sub k)
  have c : q*(q+3) = 0 := by
    apply mul_left_cancel₀ n
    linear_combination q*(q+1)*s + (1-q)*a
  rcases mul_eq_zero.mp c with g|g
  · have eq : x=2*d := by linear_combination -s + x*g
    exact Or.inl ⟨g,eq ▸ v⟩
  have eq : x=d/2 := by linear_combination (-s + x*g)/4
  exact Or.inr ⟨eq_neg_of_add_eq_zero_left g,eq ▸ v⟩

theorem dichotomy (u : Data P (logD H z) z) (b : LineValue.System H r A L f C)
    (h : Law H) (g : H z=1) (j : Value P (z^2*C) (-d))
    (k : Value P (z^3*f) 0) (n : d≠0) :
    Value P (z*L) (2*d) ∨ Value P (z*L) (d/2) := by
  obtain ⟨q,t⟩ := u.value b.gap
  rw [ratio_logD] at t
  exact (orders u (b.binary h g) t j k n).imp And.right And.right

end
end Three.LineBinary
