import IsoTaylorOrder

/-! The first-order reading of the linearized equation. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


variable [CharZero K] [CharZero E] {n : ℕ}

theorem residual (q : Row K) (u : Data P H z) (b : Value P L l)
    (v : Value P ((L-P.i l)/z^n) X) :
    Value P (((lift P q).op H L-P.i (q.leading l))/z^n) (q.indicial l n * X) := by
  have k:= (b.sub (P.const l)).mul (quadratic q u v)
  rw [sub_self,zero_mul,←mul_div_assoc] at k
  have w := (linear q l u v).add k
  rw [add_zero,←add_div] at w
  rw [expand P q l u.law (u.fixed l),add_assoc,add_sub_cancel_left]
  exact w

omit [CharZero K] in
theorem trial_zero (u : Data P H z) (a : Values P t h) (w : q.leading l=0) (p : Row K) :
    Value P ((stack z (lift P q) (lift P p) t).op H (P.i l)/z) 0 := by
  have e := u.vanish.mul (P.const (p.leading l))
  have g := (u.vanish.pow 2).mul (evaluate a u.quiet (P.const l))
  have j:=e.add g
  rw [zero_mul,zero_pow (by decide : 2≠0),zero_mul,zero_add] at j
  rw [apply_stack,trivial_row _ _ _ u.law (u.fixed l),trivial_row _ _ _ u.law (u.fixed l),
    w,map_zero]
  convert j using 1
  field_simp [u.nz]
  ring

theorem first (u : Data P H z) (a : Values P t h) (b : Value P L l)
    (e : Eqn P H z L q p t)
    (no : ∀ ρ : ℚ, 0<ρ → ρ<1 → q.indicial l (ρ:K)≠0) :
    ∃ X : K, Value P ((L-P.i l)/z) X ∧ q.indicial l 1 * X=0 := by
  have j:=at_stack q p u.vanish a
  have w := j.root u.quiet b e
  obtain ⟨X,v⟩:=u.full _ (j.first u e b (trial_zero u a w p).reg no)
  refine ⟨X,v,?_⟩
  have g:=residual q (n:=1) u b (by rwa [pow_one] : Value P ((L-P.i l)/z^1) X)
  rw [w,map_zero,sub_zero,pow_one,Nat.cast_one] at g
  have y:=u.vanish.mul (evaluate (lift_at P p) u.quiet b)
  have r:=(u.vanish.pow 2).mul (evaluate a u.quiet b)
  have k:= (g.add y).add r
  rw [zero_pow (by decide : 2≠0),zero_mul,zero_mul,add_zero,add_zero] at k
  apply k.unique
  unfold Eqn at e
  rw [apply_stack] at e
  convert P.zero using 1
  field_simp [u.nz]
  linear_combination e
end
end Three.IsoTaylor
