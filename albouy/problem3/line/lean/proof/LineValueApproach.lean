import LineValueDifference

/-! Reduce both forces and the divided difference to the specified scalar values. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {K E : Type*} [Field K] [Field E] {s t x y : E} {a b c r d : K} {P : Point K E}


theorem Value.line (g : Value P x a) (h : Value P y b) (u : a≠0) (v : b≠0) :
    Value P (LineValue.line x y) (LineValue.line a b) :=
  P.one.div (g.mul h) (mul_ne_zero u v)

theorem Value.square (g : Value P x a) (h : Value P y b) (u : a≠0) (v : b≠0) :
    Value P (LineValue.square x y) (LineValue.square a b) :=
  (g.add h).div ((g.mul h).pow 2) (pow_ne_zero 2 (mul_ne_zero u v))

theorem Value.force (g : Value P s r) (u : r≠0) (v : 1+r≠0) (a b c : K) :
    Value P (LineBalance.first (P.i a) (P.i b) (P.i c) s) (LineBalance.first a b c r) :=
  ((P.const a).add (P.const b)).neg.add ((P.const c).mul
    ((P.one.div (g.pow 2) (pow_ne_zero _ u)).sub
      (P.one.div ((P.one.add g).pow 2) (pow_ne_zero _ v))))

theorem Value.direction (g : Value P s r) (u : r≠0) (v : 1+r≠0)
    (e : s-P.i r≠0) (j : turn a b c r=0) :
    Value P (turn (P.i a) (P.i b) (P.i c) s/(s-P.i r)) (LineBalance.slope a b c r) := by
  have p := P.const r
  have h := P.one.add g
  have i := P.one.add p
  have w := increment (P.i a) (P.i b) (P.i c) (g.ne u) (p.ne u) (h.ne v) (i.ne v)
  have k : turn (P.i a) (P.i b) (P.i c) (P.i r)=0 := by
    simpa only [turn,LineBalance.second,LineBalance.first,Δ,map_add,map_sub,map_div₀,map_mul,map_one,map_neg,map_zero,map_pow]
      using congrArg P.i j
  rw [k,sub_zero] at w
  rw [←w,mul_div_cancel_left₀ _ e,←slope_eq]
  exact ((((P.const a).add (P.const b)).add
      ((P.const c).mul ((g.line p u u).sub (h.line i v v)))).add
    (((P.const b).add (P.const c)).mul (g.square p u u))).add
    (((P.const a).add (P.const c)).mul (h.square i v v))

end
end Three.LineValue
