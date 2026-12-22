import TurnPrimePlace

/-! Multiplicative predicates can be checked on monic prime factors. -/
namespace Three.TurnPrime
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero E] {ψ : K[X] →+* E}
  {D Z Y : E → E} {d : K → K} {S : Subring E} {p w : K[X]}
  {u x y H A L : E}


structure Products (ψ : K[X] →+* E) (P : E → Prop) : Prop where
  coeff : ∀ a:K,a≠0 → P (ψ (C a))
  times : ∀ {x y:E},x≠0 → y≠0 → P x → P y → P (x*y)
  divide : ∀ {x y:E},x≠0 → y≠0 → P x → P y → P (x/y)

variable {P : E → Prop}

omit [CharZero E] in
theorem Products.poly (l : Products ψ P) (i : Function.Injective ψ)
    (n : p≠0) (s : ∀ q : K[X], Prime q → q.Monic → q∣p → P (ψ q)) :
    P (ψ p) := by
  classical
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (n rfl).elim
  | h₂ b hb =>
    obtain ⟨x,k,rfl⟩:=Polynomial.isUnit_iff.mp hb
    exact l.coeff x k.ne_zero
  | h₃ b q bn h ih =>
    have m := monic_normalize h.ne_zero
    have k := s (normalize q) (prime_normalize_iff.mpr h) m (normalize_dvd_iff.mpr
      (dvd_mul_right _ _))
    have g := ih bn (fun f f₁ f₂ f₃=> s f f₁ f₂ (dvd_mul_of_dvd_right f₃ _))
    have y : P (ψ q) := by
      have e:=leadingCoeff_ne_zero.mpr h.ne_zero
      have u:=l.times ((map_ne_zero_iff _ i).mpr (C_ne_zero.mpr e))
        ((map_ne_zero_iff _ i).mpr m.ne_zero) (l.coeff _ e) k
      rwa [←map_mul,leadingCoeff_mul_normalize] at u
    rw [map_mul]
    exact l.times ((map_ne_zero_iff _ i).mpr h.ne_zero) ((map_ne_zero_iff _ i).mpr bn) y g

omit [CharZero E] in
lemma reduced (t : Parameter ψ) (n : x≠0) :
    ∃ p q : K[X],p≠0 ∧ q≠0 ∧ IsRelPrime p q ∧ x*ψ q=ψ p := by
  obtain ⟨a,b,z,e⟩:=t.cover x
  have v:=mul_ne_zero n z
  rw [e] at v
  obtain ⟨p,q,r,j,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors a
    ((map_ne_zero_iff _ t.inj).mp v) b
  rw [map_mul] at z v
  rw [map_mul,map_mul,mul_left_comm] at e
  exact ⟨p,q,(map_ne_zero_iff _ t.inj).mp (right_ne_zero_of_mul v),
    (map_ne_zero_iff _ t.inj).mp (right_ne_zero_of_mul z),j,
    mul_left_cancel₀ (left_ne_zero_of_mul z) e⟩

end
end Three.TurnPrime
