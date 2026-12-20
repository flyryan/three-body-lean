import LineCompareFinal

/-! A transverse derivation controls constants and logarithmic derivatives at the origin -/
namespace Three.LineAgreement
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k x d : K} {N : ℕ} {c : ℕ → E} {A B F : Ray K} {S : Subring K}


structure Origin (δ : K → K) (z : K) (S : Subring K) : Prop extends Local S z where
  law : Law δ
  dz : δ z = 1
  stable : Stable S δ

variable (o : Origin δ z S)
include o

lemma Origin.regular (e : δ x = 0) : x ∈ S := by
  apply Locus.transverse o.law o.stable o.reg o.ints (by rw [o.dz];exact one_ne_zero)
    (by rw [o.dz,inv_one];exact S.one_mem) (o.clear x) S.zero_mem
  rw [e,zero_mul,sub_zero,mul_zero]
  exact S.zero_mem

lemma Origin.zero (e : δ x = 0) (h : Multiple S z x) : x = 0 := by
  by_contra k
  have m : δ x⁻¹ = 0 := by rw [LineResidue.inv o.law k,e,neg_zero,zero_mul]
  exact o.impossible h (o.regular m) k

lemma Origin.bound (e : δ b = 0) (d : K) : z*(2*(b*ratio δ d)-z*δ (b*ratio δ d)) ∈ S := by
  have r : z*(b*ratio δ d) ∈ S := by
    rw [mul_left_comm]
    exact S.mul_mem (o.regular e) (o.log o.law o.stable _)
  have t := S.sub_mem (S.add_mem r (S.add_mem r r)) (S.mul_mem o.reg (o.stable _ r))
  rw [prodD o.law,o.dz] at t
  convert t using 1
  ring

end
end Three.LineAgreement
