import IsoTaylorDifference

/-! Two bounded orders before any resonant reading. -/
namespace Three.IsoTaylor
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}


variable [CharZero K] [CharZero E]

omit [CharZero K] in
theorem trial_two (u : Data P H z) (a : Values P t h) (g : q.leading l=0)
    (i : q.indicial l 1*X=0) (p : Row K) :
    Value P ((stack z (lift P q) (lift P p) t).op H (approx P l X z)/z^2)
      (q.pole 1 * X^2 + p.leading l) := by
  have f:=trial u.vanish l X
  have k := ((P.const (q.pole 1*X^2)).add (evaluate (lift_at P p) u.quiet f)).add
    (u.vanish.mul (evaluate a u.quiet f))
  rw [zero_mul,add_zero] at k
  rw [apply_stack,trial_exact u,g,i,map_zero]
  convert k using 1
  field_simp [u.nz]
  ring

theorem quadratic_reading (u : Data P H z) (a : Values P t h)
    (b : Value P L l) (e : Eqn P H z L q p t)
    (v : Value P ((L-P.i l)/z) X) (i : q.indicial l 1*X=0)
    (no : ∀ ρ : ℚ, 1<ρ → ρ<2 → q.indicial l (ρ:K)≠0) :
    ∃ Y : K, Value P ((L-approx P l X z)/z^2) Y ∧
      q.indicial l 2*Y+q.pole 1*X^2+p.leading l=0 := by
  have j := at_stack q p u.vanish a
  have w := j.root u.quiet b e
  have g := trial_two u a w i p
  have f := trial u.vanish l X
  have start : Value P ((L-approx P l X z)/z^1) 0 := by
    have y := v.sub (P.const X)
    rw [sub_self] at y
    convert y using 1
    unfold approx
    field_simp [u.nz]
    ring
  have band : ∀ ρ : ℚ, (1:ℕ)<ρ → ρ<((1:ℕ):ℚ)+1 → q.indicial l (ρ:K)≠0 := by
    norm_num
    exact no
  obtain ⟨Y,V⟩ := u.full _ (j.raise (n:=1) u e b f start g.reg band)
  refine ⟨Y,V,?_⟩
  have k := difference u j b f (n:=2) V
  rw [e,zero_sub,neg_div,Nat.cast_ofNat] at k
  rw [add_assoc,k.unique g.neg,neg_add_cancel]

end
end Three.IsoTaylor
