import LineCompareSimplify

/-! Convert the local obstruction at one divisor to an exact equality in the second coordinate -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K} [CharZero K] [CharZero E]


def condition (δ : K → K) (z s k : K) (N : ℕ) (A B F : Ray K) : Prop :=
  A.a*(2*s-z*δ s) - δ k + (N:K)*total A B F/z^2 = 0

theorem one (t₀ : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
    (q : Recurrence D Z (LineTriple.force φ z b A B F) N c) (o : 0 < N)
    (e : cofactor Z (LineTriple.force φ z b A B F) N c = φ (C s))
    (f : LineTriple.force φ z b A B F * c 1 =
        φ (C s)*φ X + φ (C k) + (N:E)*LineTriple.sum φ z A B F) :
    condition δ z s k N A B F := by
  have y : φ (C A.r) ≠ 0 :=
    (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr g.left.weight
  have da := (t₀.value A.a).2
  have dr := (t₀.value A.r).2
  rw [g.left.da,map_zero,map_zero] at da
  rw [g.left.dr,map_zero,map_zero] at dr
  unfold condition
  rw [←simplify g t₀.dz]
  apply Value.zero t₀.toParameter (test t₀ g s k N)
  refine LineResidue.obstruction (LineTriple.cross t₀ g.left g.dz) (LineTriple.simple t₀ g) q o (du t₀ g.left g.dz).2
    (t₀.value _).1 da (imageC _ _ _ _) (t₀.value _).1 dr (imageC _ _ _ _)
    (fromUnits t₀.inj (prime_X_sub_C _) C g.left.weight) y (h_reg t₀ g)
    (p_reg t₀ g s k N) (imageC _ _ _ _) ?_ ?_ e
  · unfold LineTriple.force h Ray.part
    ring
  rw [f]
  unfold LineTriple.sum p Ray.link Ray.part
  ring

end
end Three.LineCompare
