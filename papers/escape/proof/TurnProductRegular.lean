import TurnProductSmall

/-! The apparent singularity when the radial coefficient vanishes. -/
namespace Three.TurnProduct
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


theorem finite (p : Value P pt (q:K)) (l : Low P z w e T S) :
    b*w∈P.S := by
  by_cases n : q^2+q=0
  · have k : 0≤2+q:=by nlinarith
    have two : Value P 2 (2:K) := by simpa using P.nat 2
    exact remains v.data (by push_cast;exact two.add p) k (two.neg.mul l.source)
      (by rw [speed v,neg_mul,sub_eq_add_neg])
  · have g : (q:K)^2+q≠0 := by exact_mod_cast n
    exact ((row_at v p).reduce g ((((band_at v).mul p).mul l.source).add l.right)
      (by rw [mul_comm,radial v])).reg

omit [CharZero K] in
theorem readings (p : Value P pt (q:K)) (l : Low P z w e T S)
    (u : Value P (b*w) a) :
    (2+(q:K))*a=2 ∧ a*((q:K)^2+q)=q+1 := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have f:=((two.add p).mul u).sub (two.mul l.source)
  rw [← speed v] at f
  have r:=u.mul (row_at v p)
  rw [radial v] at r
  constructor
  · linear_combination f.unique (v.data.quiet.small _ u.reg)
  · simpa using r.unique ((((band_at v).mul p).mul l.source).add l.right)

end
end Three.TurnProduct
