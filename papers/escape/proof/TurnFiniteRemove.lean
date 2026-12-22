import TurnFiniteLocal

/-! A rational sum with less than a simple pole is regular. -/
namespace Three.TurnFinite
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E}


open Polynomial

omit [CharZero K] [CharZero E] in
theorem remove (m : Param P.i R j) (f : Value P R r) (u : x∈j.fieldRange)
    (g : Value P ((R-P.i r)*x) 0) : x∈P.S := by
  obtain ⟨p,q,_,e,t⟩:=cover j u
  by_cases n : q.eval r=0
  · have k : q.IsRoot r:=n
    obtain ⟨v,y⟩:=dvd_iff_isRoot.mpr k
    have l:=(m.value f v).mul g
    rw [y,map_mul,map_sub,m.X,m.const,mul_assoc,mul_left_comm] at t
    rw [t,mul_zero] at l
    have h : p.IsRoot r:=(m.value f p).unique l
    exact (not_isUnit_X_sub_C r (e (dvd_iff_isRoot.mpr h) (dvd_iff_isRoot.mpr k))).elim
  exact ((m.value f q).reduce n (m.value f p) t).reg

theorem order (s : TurnAway.Here P D z R w β e γ T S h r) :
    Value P (z*clear R (ratio (logD D R) w)) 0 := by
  obtain ⟨q,j⟩:=s.data.value s.state.nw
  have v:=TurnAway.value s
  have k : Value P 8 (8:K):=by simpa using P.nat 8
  have g:=(((v.pow 3).sub k).mul (TurnAway.gap s)).mul (v.mul j)
  rw [← change_rate] at g
  have f : (r^3-8)*N r*(r*(q:K))=0 := by
    by_cases n : N r=0
    · rw [n];ring
    by_cases l : r^3=8
    · rw [l];ring
    obtain ⟨_,t,g⟩:=TurnAway.ordinary s n l
    have d:=j.unique (unit_log s.data t g)
    rw [d];ring
  rw [f] at g
  convert g using 1
  rw [clear]
  ring

end
end Three.TurnFinite
