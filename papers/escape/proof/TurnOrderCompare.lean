import TurnShapeFinal

/-! Testing order by the logarithmic derivative in a local parameter. -/
namespace Three.TurnOrder
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b e γ T S h z x y : E} {q m : ℚ}


omit [CharZero E] [CharZero K] in
lemma quotient (l : Law H) (a : x≠0) (b : y≠0) :
    ratio H (x/y)=ratio H x - ratio H y := by
  rw [div_eq_mul_inv,LinePole.product l a (inv_ne_zero b),LineTame.ratio_inv l b,sub_eq_add_neg]

omit [CharZero E] [CharZero K] in
lemma compare (l : Law H) (a : x≠0) (b : y≠0)
    {u v : K} (c : Value P (ratio H x) u) (d : Value P (ratio H y) v) :
    Value P (ratio H (x/y)) (u-v) := by
  rw [quotient l a b]
  exact c.sub d

omit [CharZero K] in
lemma unit_log (d : Data P H z) {a : K} (v : Value P x a) (n : a≠0) :
    Value P (ratio H x) 0 :=
  LineTame.unit_value d.quiet v.reg (v.unit n)

omit [CharZero E] [CharZero K] in
lemma uniform (d : Data P H z) : Value P (ratio H z) 1 := by
  rw [ratio,d.hz,div_self d.nz]
  exact P.one

lemma positive (a : x≠0) (d : Data P H z) (h : Value P (ratio H x) (q:K))
    (t : Value P x 0) : 0<q := by
  obtain ⟨r,g,s⟩:=d.positive t a
  have e : r=q:=by exact_mod_cast s.unique h
  exact e ▸ g

lemma negative (d : Data P H z) (h : Value P (ratio H x) (q:K)) (t : x∉P.S) : q<0 := by
  obtain ⟨r,g,s⟩:=d.pole t
  have e : r=q:=by exact_mod_cast s.unique h
  exact e ▸ g

lemma invertible (d : Data P H z) (h : Value P (ratio H x) (q:K)) (a : x≠0) (n : q=0) :
    ∃ c, Value P x c ∧ c≠0 := by
  obtain ⟨c,v⟩:=d.full x (d.no_pole h n.ge)
  exact ⟨c,v,fun k=>n.not_gt (positive a d h (k ▸ v))⟩

end
end Three.TurnOrder
