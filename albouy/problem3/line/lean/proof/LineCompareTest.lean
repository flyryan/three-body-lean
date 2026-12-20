import LineCompareParts

/-! Residual test in the coefficient field by evaluation of all regular terms -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


def outcome (δ : K → K) (z s k : K) (N : ℕ) (A B F : Ray K) : K :=
  2*A.a*s - (δ s*(A.a*z)+δ k+(N:K)*
    (B.a^2*B.r*((A.a-B.a)*z)⁻¹^2+F.a^2*F.r*((A.a-F.a)*z)⁻¹^2))
    - (N:K)*A.a^2*((0-B.r*((A.a-B.a)*z)⁻¹^2)-F.r*((A.a-F.a)*z)⁻¹^2)

lemma test (t₀ : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
    (s k : K) (N : ℕ) :
    Value φ z A
     (2*φ (C A.a)*φ (C s) - Z (p φ z s k B F N) - (N:E)*φ (C A.a)^2*D (h φ z b B F))
     (outcome δ z s k N A B F) := by
  rw [dh t₀ g,zp t₀ g]
  have j := Value.scalar φ z A
  have n := Value.integer φ z A N
  have two : Value φ z A 2 2 := by simpa only [Nat.cast_ofNat] using Value.integer φ z A 2
  have zero : Value φ z A 0 0 := by simpa only [map_zero] using j 0
  have i := (Value.off t₀.inj (g.nz t₀.dz) g.lm).square
  have o := (Value.off t₀.inj (g.nz t₀.dz) g.rl.symm).square
  have U := (((j (δ s)).mul (Value.position φ z A)).add (j (δ k))).add
    (n.mul (((((j B.a).square).mul (j B.r)).mul i).add ((((j F.a).square).mul (j F.r)).mul o)))
  have W := (zero.sub ((j B.r).mul i)).sub ((j F.r).mul o)
  exact ((((two.mul (j A.a)).mul (j s)).sub U).sub ((n.mul (j A.a).square).mul W))

end
end Three.LineCompare
