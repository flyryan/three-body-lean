import LineRingFinal

/-! Constant rescaling of every local orbit and of both moments. -/
namespace Three.LineMoment
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {P : LineValue.Point K E} {H : E → E} {z : E} {n : ℕ} {B : Fin (n+1) → E} {a b c d e f : K}


variable {W p q α μ : E}

omit [CharZero K] [CharZero E] in
theorem scale (t : Table P H z B W p q α μ d e f) (k : K) :
    Table P H z (fun j => P.i k * B j) W (P.i k * p) (P.i k * q) (P.i k * α)
      (P.i k * μ) (k^2*d) (k^2*e) (k^2*f) := by
  have h (x : E) : H (P.i k * x) = P.i k * H x := by
    rw [prodD t.site.law,t.site.constant,zero_mul,zero_add]
  refine ⟨t.site,?_,?_,?_,?_,?_⟩
  · intro i
    rw [←mul_sub,mul_div_assoc]
    exact P.S.mul_mem (P.constant _) (t.close _)
  · intro i
    rw [h,mul_div_assoc]
    exact P.S.mul_mem (P.constant _) (t.rate _)
  · intro i
    have r := t.orbit i
    unfold LineWall.cleared at r ⊢
    rw [h,h]
    linear_combination (P.i k)^2 * r
  · rw [←Finset.mul_sum,t.mean]
    ring
  have eq (i) : (P.i k * B i - P.i k * μ)^2=(P.i k)^2*(B i-μ)^2 := by
    rw [←mul_sub,mul_pow]
  simp_rw [eq]
  rw [←Finset.mul_sum,t.variance]
  simp only [map_mul,map_pow]
  ring

end
end Three.LineMoment
