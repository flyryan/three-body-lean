import LineValuePoint

/-! Nonzero values are units. Every finite element has a unique value when one exists. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {K E : Type*} [Field K] [Field E] {x y z : E} {a b c : K}


variable {P : Point K E}

theorem Point.nonzero (P : Point K E) (h : a ≠ 0) : ¬Multiple P.S P.u (P.i a) := by
  intro k
  refine P.loc.impossible k ?_ ((map_ne_zero_iff _ P.i.injective).mpr h)
  rw [←map_inv₀]
  exact P.constant _

theorem Value.unique (h : Value P x a) (k : Value P x b) : a=b := by
  have l := (h.sub k)
  rw [sub_self] at l
  have v := l.neg
  rw [neg_zero,Value,zero_sub,map_neg,neg_neg] at v
  exact sub_eq_zero.mp (by by_contra e; exact P.nonzero e v)

theorem Value.ne (h : Value P x a) (e : a≠0) : x≠0 := by
  rintro rfl
  exact e (h.unique P.zero)

theorem Value.unit (h : Value P x a) (e : a≠0) : x⁻¹∈P.S :=
  (P.loc.decide h.reg).resolve_right (fun k => e (h.unique (Value.small.mpr k)))

theorem Value.inv (h : Value P x a) (e : a≠0) : Value P x⁻¹ a⁻¹ := by
  have n := h.ne e
  have t := h.unit e
  have q := (map_ne_zero_iff P.i P.i.injective).mpr e
  have d := P.constant a⁻¹
  rw [map_inv₀] at d
  unfold Value at *
  rw [map_inv₀]
  have j := (small_zero P).minus ((h.times t).times d)
  convert j using 1
  field_simp
  ring

theorem Value.div (h : Value P x a) (k : Value P y b) (e : b ≠ 0) :
    Value P (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv e)

theorem Value.pow (h : Value P x a) (n : ℕ) : Value P (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact P.one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Point.nat (P : Point K E) (n : ℕ) : Value P (n:E) (n:K) := by
  simpa only [map_natCast] using P.const (n:K)

theorem Value.reduce {r : E} (h : Value P x a) (e : a ≠ 0)
    (u : Value P y b) (w : x*r=y) : Value P r (b/a) := by
  have k := u.div h e
  rw [←w,mul_div_cancel_left₀ _ (h.ne e)] at k
  exact k

end
end Three.LineValue
