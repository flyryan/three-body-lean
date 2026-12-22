import LineBranchSetup

/-! A branch has no finite poles away from zero and minus one. -/
namespace Three.LineBranch
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x A B : E} {i : K →+* E} {a b c : K}
  {X U F : Fin (n+1) → E}


omit [CharZero K] [CharZero E] in
theorem point_of_shift {t : K} (v : Value P (s-P.i t) 0) : Value P s t := by
  simpa only [sub_add_cancel,zero_add] using v.add (P.const t)

omit [CharZero K] [CharZero E] in
theorem torque_at (a b c : K) {t : K} (v : Value P s t) (h : t≠0) (k : 1+t≠0) :
    Value P (turn (P.i a) (P.i b) (P.i c) s) (turn a b c t) := by
  have w := (((P.const a).sub (((P.const b).add (P.const c)).div (v.pow 2)
    (pow_ne_zero _ h))).sub ((P.const a).div ((P.one.add v).pow 2) (pow_ne_zero _ k)))
  exact w.sub (v.mul (v.force h k a b c))

theorem regular_at {t : K} (u : Data P (logD D z) z)
    (v : Value P s t) (h : t≠0) (k : 1+t≠0)
    (r : LineValue.System D x A B (LineBalance.first (P.i a) (P.i b) (P.i c) s)
       (turn (P.i a) (P.i b) (P.i c) s)) :
    B∈P.S := by
  have j := (torque_at a b c v h k).reg
  obtain ⟨q,g⟩ := u.value r.gap
  rw [ratio_logD] at g
  have w : A∈P.S := by
    apply u.detect
    rw [logD,r.first,mul_add,mul_left_comm]
    exact P.S.add_mem (P.S.mul_mem j g.reg)
      (P.S.mul_mem u.vanish.reg (v.force h k a b c).reg)
  apply u.detect
  rw [logD,r.second]
  exact P.S.mul_mem u.vanish.reg (P.S.sub_mem (P.S.mul_mem (LineBinary.two P).reg j) w)

theorem ListEq.regular (r : ListEq i D s a b c X U F) (t : Charts i D s)
    (y : K) (h : y≠0) (k : 1+y≠0) :
    ∃ P : LineValue.Point K E, P.i=i ∧ Value P s y ∧ ∀ j, F j∈P.S := by
  obtain ⟨P,rfl,v⟩ := t.place y
  have w := point_of_shift v.vanish
  exact ⟨P,rfl,w,fun j => regular_at v w h k (r j)⟩

end
end Three.LineBranch
