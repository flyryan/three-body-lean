import IsoTransportFinal

/-! A separating rational function determines derivatives on the upper field. -/
namespace Three.IsoDerivative
noncomputable section
open ZPlane LinePole LineField Polynomial LineChart IsoTransport
variable {K L : Type*} [Field K] [Field L] {ρ : FieldOf K →+* L}
  {D Z : FieldOf K → FieldOf K} {δ : K → K} {P Q : FieldOf K → L} {A : FieldOf K}


lemma unique_at (u : Rule ρ P) (v : Rule ρ Q)
    (t : LineField.Chart (put K) D Z δ) (n : D A ≠ 0)
    (a : P A=Q A) (s : ∀ c, P (scalar K c)=Q (scalar K c))
    (f : FieldOf K) : P f = Q f := by
  let r := fun x => P x - Q x
  let d := r (coordinate K)
  have j : Rule ρ r := u.minus v
  have k : Rule ρ (fun x => d * ρ (D x)) := (t.dx.post ρ).scale d
  have z : ∀ x, r x = d * ρ (D x) := by
    apply LineChart.unique j k
    · change d = d * ρ (D (put K X))
      rw [t.variable.1,map_one,mul_one]
    intro c
    change P (scalar K c)-Q (scalar K c) = d*ρ (D (put K (C c)))
    rw [s,sub_self,(t.value c).1,map_zero,mul_zero]
  have zero : d=0 := by
    apply (mul_eq_zero.mp ((z A).symm.trans (sub_eq_zero.mpr a))).resolve_right
    exact (map_ne_zero_iff _ ρ.injective).mpr n
  exact sub_eq_zero.mp ((z f).trans (by rw [zero,zero_mul]))

end
end Three.IsoDerivative
