import TurnFiniteRemove

/-! Finite nonzero places of both rational sums. -/
namespace Three.TurnFinite
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E}


variable (s : Family P.i D R e γ T S h F) (n : r≠0)
  (g : Data P (logD D (R-P.i r)) (R-P.i r))
include s n g

theorem bounds :
    Value P ((R-P.i r)*total F) 0 ∧
    Value P ((R-P.i r)*clear R (logs (logD D R) F)) 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [total,clear,logs,Finset.sum_empty,mul_zero]
    exact ⟨P.zero,P.zero⟩
  | @insert w G nw ih =>
    obtain ⟨y₁,y₂⟩:=ih (shrink s (Finset.subset_insert w G))
    obtain ⟨β,k⟩:=s.solves w (Finset.mem_insert_self _ _)
    have l : TurnAway.Here P D (R-P.i r) R w β e γ T S h r:=⟨g,k,rfl,n,s.axis⟩
    rw [show total (insert w G)=w+total G by simp [total,nw],
      show logs (logD D R) (insert w G)=ratio (logD D R) w+logs (logD D R) G by simp [logs,nw]]
    constructor
    · rw [mul_add]
      simpa using (slight l).add y₁
    · rw [clear,mul_add,mul_add]
      simpa [clear] using (order l).add y₂

theorem roots (a : r^3=8) :
    ∃ q : ℚ, 0≤q ∧ Value P (clear R (logs (logD D R) F)) (24*N r*(q:K)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simpa [clear,logs] using P.zero⟩
  | @insert w G nw ih =>
    obtain ⟨q,d,t⟩:=ih (shrink s (Finset.subset_insert w G))
    obtain ⟨β,k⟩:=s.solves w (Finset.mem_insert_self _ _)
    have l : TurnAway.Here P D (R-P.i r) R w β e γ T S h r:=⟨g,k,rfl,n,s.axis⟩
    obtain ⟨y,v,u⟩:=root l a
    refine ⟨y+q,add_nonneg v d,?_⟩
    rw [show logs (logD D R) (insert w G)=ratio (logD D R) w+logs (logD D R) G by simp [logs,nw],
      clear,mul_add,Rat.cast_add,mul_add (24*_)]
    exact u.add t

end
end Three.TurnFinite
