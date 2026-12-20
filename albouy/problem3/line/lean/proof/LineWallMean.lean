import LineWallExtract

/-! Take the mean of a quadratic in the displacement from the limiting value. Only the first two moments enter. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

theorem Silent.scale (l : At P H z) (h : Silent P H x) (c : K) :
    Silent P H (P.i c*x) := by
  obtain ⟨w,b⟩ := h
  refine ⟨P.i c*w,?_⟩
  rw [prodD l.law,l.constant,zero_mul,zero_add,← mul_sub]
  simpa only [mul_zero] using (P.const c).mul b

theorem Table.shift {F : Fin (n+1) → E}
    (t : Table P H z F W p q α μ d e f) (A B : E) :
    ∑ i, (A * (F i-α)^2 + B*(F i-α)) =
      ((n:E)+1) * (A * (z^2*(P.i d + P.i e*z + P.i f*z^2) + (μ-α)^2) + B*(μ-α)) := by
  calc
    _ = ∑ i, (A*(F i-μ)^2 + (2*A*(μ-α)+B)*(F i-μ) +
        (A*(μ-α)^2+B*(μ-α))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,t.variance,Finset.sum_sub_distrib,t.mean]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring

theorem Table.pull [CharZero E] {F : Fin (n+1) → E}
    (t : Table P H z F W p q α μ d e f) {A B : E}
    (h : ∀ i, Silent P H ((A*(F i-α)^2+B*(F i-α))/z^k)) :
    Silent P H ((A * (z^2*(P.i d + P.i e*z + P.i f*z^2) + (μ-α)^2) + B*(μ-α))/z^k) := by
  have g := Silent.sum t.site.law Finset.univ h
  rw [← Finset.sum_div,t.shift A B] at g
  have j : (n:E)+1 ≠ 0 := by rw [← Nat.cast_succ];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have v := g.scale t.site (((n:K)+1)⁻¹)
  rw [map_inv₀,map_add,map_natCast,map_one,← mul_div_assoc,← mul_assoc,
    inv_mul_cancel₀ j,one_mul] at v
  exact v

end
end Three.LineWall
