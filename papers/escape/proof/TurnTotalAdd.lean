import TurnTotalRecord

/-! Contributions of a unit and a simple pole to the two sums. -/
namespace Three.TurnTotal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum TurnEnd TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C : ℕ}


variable [DecidableEq E] (n : w∉F) (t : Table P H z F T A B C u)
include n

omit [CharZero K] [CharZero E] in
theorem join_log (r : Rate P z (ratio H w) a) (s : Rate P z (logs H F) b) :
    Rate P z (logs H (insert w F)) (a+b) := by
  rw [show logs H (insert w F)=ratio H w+logs H F by simp [logs,n]]
  exact add r s

omit [CharZero K] [CharZero E] in
theorem join_size : total (insert w F)=w+total F := by simp [total,n]

include t

omit [CharZero K] [CharZero E] in
theorem plain (d₀ : Data P D z) (k : T≠0) (r : Rate P z (ratio H w) 0)
    (f : Flat P z w (1/T)) : Table P H z (insert w F) T (A+1) B C u := by
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card];omega,fun v=>(k v).elim,
    t.large,by simpa using join_log n r t.rate,?_,?_⟩
  · intro h
    rw [join_size n]
    convert (f.value d₀).add (t.value h) using 1 <;> first | ring1 | (push_cast; ring)
  · intro h j
    rw [join_size n]
    convert f.add (t.flat h j) using 1
    push_cast
    ring

omit [CharZero K] [CharZero E] in
theorem once (r : Rate P z (ratio H w) 1) (g : Value P (w-P.i a/z) 0) :
    Table P H z (insert w F) T A (B+1) C (a+u) := by
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card];omega,t.units,t.large,?_,?_,by omega⟩
  · convert join_log n r t.rate using 1
    unfold amount
    push_cast
    ring
  · intro h
    rw [join_size n,map_add]
    convert g.add (t.value h) using 1 <;> ring

omit [CharZero K] [CharZero E] in
theorem four (k : T=0) (r : Rate P z (ratio H w) 4) :
    Table P H z (insert w F) T A B (C+1) u := by
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card];omega,t.units,fun p=>(p k).elim,
    ?_,by omega,by omega⟩
  convert join_log n r t.rate using 1
  unfold amount
  push_cast
  ring

end
end Three.TurnTotal
