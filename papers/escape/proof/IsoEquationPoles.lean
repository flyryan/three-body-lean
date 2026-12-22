import IsoEquationFinite

/-! No pole at an ordinary finite place or at either critical point. -/
namespace Three.IsoEquation
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoEnds LineBranch LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [CharZero K] [CharZero E]

lemma plain {r : K} (v : r≠0) (g : r^2≠1) (e : K) (x : ℚ) (h : x<0) :
    (finiteRow e r 0 0 (r^2-1)).pole x ≠ 0 := by
  rw [show (finiteRow e r 0 0 (r^2-1)).pole x = r^4*(r^2-1)*x*((x:K)-1) by
    simp only [finiteRow,Row.pole];ring]
  have c : (x:K)≠0 := by exact_mod_cast h.ne
  have d : (x:K)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show x≠1 by linarith))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (sub_ne_zero.mpr g)) c) d

lemma critical {r : K} (v : r≠0) (g : r^2=1) (e : K) (x : ℚ) (h : x<0) :
    (finiteRow e r 0 1 (r+r)).pole x ≠ 0 := by
  rw [show (finiteRow e r 0 1 (r+r)).pole x = r^3*x*(2*(x:K)-1) by
    simp only [finiteRow,Row.pole]
    linear_combination 2*r^3*x*((x:K)-1)*g]
  have c : (x:K)≠0 := by exact_mod_cast h.ne
  have d : 2*(x:K)-1≠0 := by exact_mod_cast (show 2*x-1≠0 by linarith)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) c) d

theorem regular {w : E} {r : K} (v : r≠0) (l : Law D) (g : D w=1)
    (u : Data P (logD D w) w) (a : w=R-P.i r) (s : Sol D R b (P.i e)) :
    b ∈ P.S := by
  have f : Value P R r := by
    unfold Value
    rw [←a]
    exact Value.small.mp u.vanish
  by_cases k : r^2=1
  · have m := finite_values f u.vanish P.one (f.add (P.const r)) e
    refine m.regular u (finite_eq l g s ?_) (critical v k e)
    rw [a,mul_one,mul_comm,←sq_sub_sq,←map_pow,k,map_one]
  have m := finite_values f u.vanish u.vanish ((f.pow 2).sub P.one) e
  exact m.regular u (finite_eq l g s (mul_comm _ _)) (plain v k e)

end
end Three.IsoEquation
