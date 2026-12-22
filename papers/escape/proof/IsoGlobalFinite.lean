import IsoGlobalOrigin

/-! Clearing the sole possible finite denominator of the cofactor. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


def off_zero (φ : K[X] →+* E) (D Z : E → E) (A H : E) :=
  ∀ p : K[X], ∀ j : Prime p, ¬ p ∣ X → A ∈ atPrime φ j ∧
   (H∈atPrime φ j ∨ ∃ u, Crossing (atPrime φ j) u D (IsoResidue.along D Z A) ∧
     Simple (atPrime φ j) u H)

omit [CharZero K] [CharZero E] in
theorem transfer (w : Function.Injective φ) {f : K[X]} (i : Prime f) (j : Prime p)
    (u : p ∣ f) : atPrime φ i ≤ atPrime φ j := by
  have v:=(j.irreducible.associated_of_dvd i.irreducible u)
  exact atPrime_le w i (image φ j) (fun _ k => inverse w j (fun r => k (v.dvd_iff_dvd_left.mp r)))

theorem finite (t : LineField.Chart φ D Z δ) (o : off_zero φ D Z A H)
    (i : φ X*A ∈ atPrime φ prime_X) (v : H ∈ atPrime φ prime_X)
    (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (e : D L = cofactor (IsoResidue.along D Z A) H N c) :
    φ X ^ 2 * cofactor (IsoResidue.along D Z A) H N c ∈ φ.range := by
  apply Locus.polynomial t.inj (fraction_mem t.toParameter _)
  intro f j
  by_cases k : f ∣ X
  · exact transfer t.inj prime_X j k (origin t i v (c N))
  obtain ⟨a,y⟩ := o f j k
  apply (atPrime φ j).mul_mem ((atPrime φ j).pow_mem (image φ j X) 2)
  rcases y with h|⟨_,g,u⟩
  · apply t.no_simple j e
    rw [cofactor,mul_left_comm]
    exact (atPrime φ j).mul_mem h ((local_at t.toParameter j).log
      (IsoResidue.law t.dx t.dy) (IsoResidue.stable (t.stableD j) (t.stableZ j) a) _)
  exact LinePole.remove g u r e
end
end Three.IsoGlobal
