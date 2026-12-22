import LineAverageLocal

/-! All three local coefficients are recovered from the single mean. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


variable {F : Fin (n+1) → E} {L X Y : Fin (n+1) → K}

theorem readings (d : Law H) (r : ∀ i, Reading P H z (F i) (L i) (X i) (Y i)) :
    Reading P H z (avg F) (avg L) (avg X) (avg Y) := by
  have k : (avg F-P.i (avg L))/z=avg (fun j => (F j-P.i (L j))/z) := by
    rw [avg_map,avg_div,avg_sub]
  refine ⟨values (fun i => (r i).leading),?_,?_,?_⟩
  · rw [k];exact values (fun i => (r i).start)
  · rw [derive d,←avg_div];exact regular (fun i => (r i).rate)
  rw [k,coeff d]
  exact values (fun i => (r i).result)

omit [CharZero K] [CharZero E] in
theorem unique {l m b c d : K} (r : Reading P H z x l a b) (s : Reading P H z x m c d) :
    l=m ∧ a=c ∧ b=d := by
  have e := r.leading.unique s.leading
  subst m
  exact ⟨rfl,r.start.unique s.start,r.result.unique s.result⟩

theorem fractional (l : Law H) {a b c : K}
    (r : ∀ i, ∃ X, Reading P H z (F i) (2*(b+c)) X (a*(X-2*a)/(b+c))) :
    ∃ X, Reading P H z (avg F) (2*(b+c)) X (a*(X-2*a)/(b+c)) := by
  choose X w using r
  have t := readings l w
  rw [avg_const,avg_div,avg_mul,avg_sub,avg_const] at t
  exact ⟨_,t⟩

end
end Three.LineAverage
