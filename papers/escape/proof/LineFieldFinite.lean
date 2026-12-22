import LineFieldMotion

/-! Every finite denominator disappears, and the constants of D are precisely the coefficient field. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E}


def clean (φ : K[X] →+* E) (D Z : E → E) (H : E) :=
  ∀ p : K[X], ∀ a : Prime p, H ∈ atPrime φ a ∨
    ∃ u, Crossing (atPrime φ a) u D Z ∧ Simple (atPrime φ a) u H

variable (t : Chart φ D Z δ)
include t

theorem polynomial_cofactor (b : clean φ D Z H) (q : Recurrence D Z H N c)
    (e : D x = cofactor Z H N c) : cofactor Z H N c ∈ φ.range := by
  apply Locus.polynomial t.inj (fraction_mem t.toParameter _)
  intro f h
  rcases b f h with k|⟨_,a,v⟩
  · apply t.no_simple h e
    rw [cofactor,mul_left_comm]
    exact (atPrime φ h).mul_mem k
      ((local_at t.toParameter h).log t.dy (t.stableZ h) _)
  exact LinePole.remove a v q e

theorem constant (g : D x = 0) : ∃ b : K, x = φ (C b) := by
  have j : x ∈ φ.range := by
    apply Locus.polynomial t.inj (fraction_mem t.toParameter _)
    intro p a
    have l := local_at t.toParameter a
    have r : D (φ p) ≠ 0 := by rw [t.var];exact nz t.inj (transverse a)
    have v : (D (φ p))⁻¹ ∈ atPrime φ a := by rw [t.var];exact inverse t.inj a (transverse a)
    apply Locus.transverse t.dx (t.stableD a) l.reg l.ints r v (l.clear x) (atPrime φ a).zero_mem
    rw [g,zero_mul,sub_zero,mul_zero]
    exact (atPrime φ a).zero_mem
  obtain ⟨p,rfl⟩ := j
  rw [t.var,map_eq_zero_iff _ t.inj] at g
  exact ⟨_,congrArg φ (eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp g))⟩

end
end Three.LineField
