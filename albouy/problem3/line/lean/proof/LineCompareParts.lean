import LineCompareInverse

/-! Regular parts of the potential and the first coefficient -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


def h (φ : K[X] →+* E) (z b : K) (B F : Ray K) : E :=
  φ (C b) + B.part φ z + F.part φ z

def p (φ : K[X] →+* E) (z s k : K) (B F : Ray K) (N : ℕ) : E :=
  φ (C s)*φ X+φ (C k)+(N:E)*(B.link φ z + F.link φ z)

variable (t₀ : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
include t₀ g

lemma h_reg : h φ z b B F ∈ ringAt φ z A := by
  let R := ringAt φ z A
  exact R.add_mem (R.add_mem (imageC _ _ _ _) (regular t₀.inj (g.nz t₀.dz) g.lm))
    (regular t₀.inj (g.nz t₀.dz) g.rl.symm)

lemma p_reg (s k : K) (N : ℕ) : p φ z s k B F N ∈ ringAt φ z A := by
  let R := ringAt φ z A
  exact R.add_mem (R.add_mem (R.mul_mem (imageC _ _ _ _) (image _ (prime_X_sub_C _) _))
    (imageC _ _ _ _)) (R.mul_mem (LineResidue.integer R N)
      (R.add_mem (R.mul_mem (imageC _ _ _ _) (regular t₀.inj (g.nz t₀.dz) g.lm))
        (R.mul_mem (imageC _ _ _ _) (regular t₀.inj (g.nz t₀.dz) g.rl.symm))))

lemma dh :
    D (h φ z b B F) =
      (0-φ (C B.r)*(B.u φ z)⁻¹^2) - φ (C F.r)*(F.u φ z)⁻¹^2 := by
  unfold h
  rw [t₀.dx.add,t₀.dx.add,(t₀.value _).1,(split t₀ g.mid g.dz).1,(split t₀ g.right g.dz).1]
  ring

lemma zp (s k : K) (N : ℕ) :
    Z (p φ z s k B F N) =
      φ (C (δ s))*φ X+φ (C (δ k))+(N:E)*
        (φ (C B.a)^2*φ (C B.r)*(B.u φ z)⁻¹^2 + φ (C F.a)^2*φ (C F.r)*(F.u φ z)⁻¹^2) := by
  unfold p
  rw [t₀.dy.add,t₀.dy.add,prodD t₀.dy,prodD t₀.dy,(t₀.value s).2,t₀.variable.2,
    (t₀.value k).2,LineField.number t₀.dy,t₀.dy.add,(paired t₀ g.mid g.dz).2,
    (paired t₀ g.right g.dz).2]
  ring

end
end Three.LineCompare
