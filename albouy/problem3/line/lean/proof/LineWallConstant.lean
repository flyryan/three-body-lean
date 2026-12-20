import LineWallOperator

/-! The averaged quadratic may also have a constant term. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

theorem Table.extra [CharZero E] {F : Fin (n+1) → E}
    (t : Table P H z F W p q α μ d e f) {A B C : E}
    (h : ∀ i, Silent P H ((A*(F i-α)^2+B*(F i-α)+C)/z^k)) :
    Silent P H ((A*(z^2*(P.i d+P.i e*z+P.i f*z^2)+(μ-α)^2)+B*(μ-α)+C)/z^k) := by
  have g := Silent.sum t.site.law Finset.univ h
  rw [← Finset.sum_div,Finset.sum_add_distrib,t.shift A B] at g
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,←mul_add] at g
  have j : (n:E)+1 ≠ 0 := by rw [← Nat.cast_succ];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have v := g.scale t.site (((n:K)+1)⁻¹)
  rw [map_inv₀,map_add,map_natCast,map_one,← mul_div_assoc,← mul_assoc,
    inv_mul_cancel₀ j,one_mul] at v
  exact v

end
end Three.LineWall
