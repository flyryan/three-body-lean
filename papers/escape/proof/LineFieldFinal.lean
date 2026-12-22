import LineFieldLeading

/-! A cofactor with a rational transverse primitive depends on the second coordinate alone. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E}


omit [CharZero E] in
lemma number (d : Law D) (n : ℕ) : D (n:E) = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero,d.zero]
  | succ n ih => rw [Nat.cast_succ,d.add,d.one,ih,add_zero]

theorem form (t : Chart φ D Z δ) (f : clean φ D Z H) (h : H ≠ 0)
    (j : limit φ H b) (q : Recurrence D Z H N c) (r : D x = -Z H) :
    ∃ a B : K, a ≠ 0 ∧ cofactor Z H N c = φ (C (b * ratio δ a)) ∧
      H*c 1 = φ (C (b * ratio δ a))*φ X + φ (C B) + (N:E)*x := by
  have e : D (H*c 1 - (N:E)*x) = cofactor Z H N c := by
    rw [t.dx.sub,prodD t.dx (N:E),number t.dx,r,LinePole.first t.dx t.dy h q]
    ring
  obtain ⟨a,k,y⟩ := limit.log_frac t q.last
  have g : cofactor Z H N c = φ (C (b * ratio δ a)) :=
    limit.unique t.inj (polynomial_cofactor t f q e) (j.mul y)
  have u : D (H*c 1 - (N:E)*x - φ (C (b * ratio δ a))*φ X) = 0 := by
    rw [t.dx.sub,e,g,prodD t.dx,(t.value _).1,t.variable.1]
    ring
  obtain ⟨B,v⟩ := constant t u
  exact ⟨a,B,k,g,by linear_combination v⟩

end
end Three.LineField
