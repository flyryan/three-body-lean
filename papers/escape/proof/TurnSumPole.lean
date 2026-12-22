import TurnSumRegular

/-! A second pole would duplicate one of the elements already present. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


variable [DecidableEq E] (n : w∉F) (t : Origin P (logD D z) z F e γ T S A B C u)
  (g : Data P (logD D z) z) (s : Family P.i D z e γ T S h F)
include n t g s

theorem extra {β : E} (v : TurnZero.Near P D z w β e γ T S h) (k : w∉P.S)
    (r : Record P (logD D z) z w (-3) (TurnOdd.p2 γ T S) (TurnRoots.polar T S)
      (TurnStart.coeff γ T S) (TurnStart.slope T S) (TurnFifth.fifth_term γ T S)) :
    Origin P (logD D z) z (insert w F) e γ T S A B 1 u := by
  have c : C=0:=by
    rcases t.pole with l|⟨x,j,q⟩
    · exact l
    obtain ⟨_,f⟩:=single s g j
    exact (n ((TurnTwin.unique f v q k) ▸ j)).elim
  subst C
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card],?_,?_,le_rfl,
    .inr ⟨w,Finset.mem_insert_self _ _,k⟩⟩
  · rw [show logs (logD D z) (insert w F)=ratio (logD D z) w+logs (logD D z) F by simp [logs,n]]
    convert log_add g.law r.log t.log using 1 <;> simp [residue,second] <;> ring
  · rw [show total (insert w F)=w+total F by simp [total,n]]
    convert fifth_add r.fifth t.fifth using 1 <;> simp <;> ring

end
end Three.TurnSum
