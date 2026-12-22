import LineAverageFlags

/-! Represent either type of branch by a zero or one and the same linear equation. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


variable {a b c : K}

def Alternatives (P : LineValue.Point K E) (H : E → E) (z x : E) (a b c : K) :=
    (∃ X : K, Reading P H z x (2*(a+c)) X (-4*b-c*(X+2*c)/(a+c))) ∨
    (a-c)*(5*a-4*b+5*c)=0 ∧
      Reading P H z x ((a+c)/2) (-c) (7*b/2+c^2/(2*(a+c)))

omit [CharZero E] in
theorem label (d : a+c≠0) (r : Alternatives P H z x a b c) :
    ∃ (w : ℚ) (X : K), 0≤w ∧ w≤1 ∧ (w ≠ 0 → (a-c)*(5*a-4*b+5*c)=0) ∧
      Reading P H z x (LineWall.cap a c (w:K)) X (term a b c (w:K) X) := by
  rcases r with ⟨X,k⟩|⟨m,k⟩
  · refine ⟨0,X,le_rfl,by norm_num,fun p => (p rfl).elim,?_⟩
    simpa [LineWall.cap,term] using k
  refine ⟨1,-c,by norm_num,le_rfl,fun _ => m,?_⟩
  unfold LineWall.cap term
  rw [Rat.cast_one]
  convert k using 1 <;> field_simp <;> ring

end
end Three.LineAverage
