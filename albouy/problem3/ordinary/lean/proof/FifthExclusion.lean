import ResidualRigidity

/-! On an arbitrary joint level with nonzero angular vector, an
additional single independent invariant equation is impossible.
The level parameter may be algebraic, including zero. -/
namespace Three.RealPhase.Data
noncomputable section
variable {m : Data} {c : ℝ} {p : Poly K} {J : Ideal (Poly K)}

/-- A nonzero integral on the residual level divides a nonzero
polynomial in the angular components in its coordinate ring. -/
theorem integral_divides (n : ¬m.productLevel c∣p) (f : m.productLevel c∣m.system.flow p) :
    ∃ a∈(m.angularClass c).range, a≠0 ∧ cut (m.productLevel c) p∣a := by
  have _i := m.prod_span c
  let A := m.ResidualRing c
  let E := FractionRing A
  let ψ := algebraMap A E
  have inj : Function.Injective ψ := IsFractionRing.injective A E
  let : CharZero E := cut_char (cut (m.productLevel c)) ψ
  by_contra! bad
  have r : cut (m.productLevel c) p≠0 := fun v => n (cut_zero.mp v)
  obtain ⟨U,d,u,h⟩ := separate ψ inj (m.angularClass c).range _ _ r (dvd_refl _)
    (fun a ha v => by_contra fun z => bad a ha z v)
  have z := residual_rigidity d u f
  exact zero_ne_one (z.symm.trans h)

theorem no_candidate (m : Data) (c : ℝ) (J : Ideal (Poly K)) : ¬m.Candidate c J := by
  intro v
  obtain ⟨p,h,n,f⟩ := v.integral
  obtain ⟨a,u,z,d⟩ := integral_divides n f
  exact z (v.dense h a u d)

theorem no_remaining {P : Ideal Phase} (v : m.Remaining c P) : False :=
  no_candidate m c _ v.lift

theorem fifth_excluded (m : Data) (h : ℝ) {ℓ : V ℝ} (l : ℓ≠0) : ¬m.fifth h ℓ := by
  intro f
  obtain ⟨J,v⟩ := candidate_orbits l f
  exact no_candidate m _ J v

#print axioms integral_divides
#print axioms no_candidate
#print axioms fifth_excluded
end
end Three.RealPhase.Data
