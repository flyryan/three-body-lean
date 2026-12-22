import LinePoleFinal

/-! One rational variable, with a transverse derivative and a derivative of the coefficients. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E}


structure Chart (φ : K[X] →+* E) (D Z : E → E) (δ : K → K) : Prop extends Parameter φ where
  dx : Law D
  dy : Law Z
  dz : Law δ
  var : ∀ p, D (φ p) = φ (derivative p)
  par : ∀ p, Z (φ p) = φ (byCoeff dz p)

omit [CharZero K] [CharZero E] in
theorem fraction_mem (t : Parameter φ) (x : E) : x ∈ (fraction t.inj).range := by
  obtain ⟨p,q,n,e⟩ := t.cover x
  exact ⟨algebraMap K[X] (FractionRing K[X]) p / algebraMap K[X] (FractionRing K[X]) q,
    by rw [map_div₀,fraction.of,fraction.of,←e,mul_div_cancel_right₀ _ n]⟩

theorem local_at (t : Parameter φ) (a : Prime p) :
    Local (atPrime φ a) (φ p) :=
  ⟨image φ a _,(map_ne_zero_iff _ t.inj).mpr a.ne_zero,nonunit t.inj a,
    fun g => dichotomy t.inj a g,fun x => clear t.inj a (fraction_mem t x),integers t.inj a C⟩

lemma transverse (a : Prime p) : ¬p ∣ derivative p := by
  have k : p.natDegree ≠ 0 := by
    intro e
    have u := eq_C_of_natDegree_eq_zero e
    have t := a.ne_zero
    rw [u] at t
    apply a.not_isUnit
    rw [u,isUnit_C]
    exact isUnit_iff_ne_zero.mpr (fun q => t (by rw [q,map_zero]))
  exact fun i => (natDegree_derivative_lt k).not_ge
    (natDegree_le_of_dvd i (fun e => k (derivative_eq_zero.mp e)))

end
end Three.LineField
