import LineFieldValue

/-! The logarithmic derivative of a rational function has the logarithmic derivative of its leading coefficient at infinity. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E} {a : K}


variable (t : Chart φ D Z δ)
include t

theorem limit.log_poly (v : p ≠ 0) :
    limit φ (ratio Z (φ p)) (ratio δ p.leadingCoeff) := by
  refine ⟨byCoeff t.dz p,p,v,?_,?_,?_⟩
  · rw [ratio,t.par,div_mul_cancel₀ _ ((map_ne_zero_iff _ t.inj).mpr v)]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i y
    rw [byCoeff_at,coeff_eq_zero_of_natDegree_lt y,t.dz.zero]
  rw [byCoeff_at,coeff_natDegree,ratio,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr v)]

theorem limit.log_frac (v : x ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ limit φ (ratio Z x) (ratio δ a) := by
  obtain ⟨p,q,n,e⟩ := t.cover x
  have i := (map_ne_zero_iff _ t.inj).mp n
  have b := (map_ne_zero_iff _ t.inj).mp (show φ p ≠ 0 by rw [←e];exact mul_ne_zero v n)
  have h := leadingCoeff_ne_zero.mpr b
  have k := leadingCoeff_ne_zero.mpr i
  refine ⟨p.leadingCoeff / q.leadingCoeff,div_ne_zero h k,?_⟩
  have w := (limit.log_poly t b).sub (limit.log_poly t i)
  rw [←e,LinePole.product t.dy v n,add_sub_cancel_right] at w
  have y := LinePole.product t.dz (div_ne_zero h k) k
  rw [div_mul_cancel₀ _ k] at y
  rwa [eq_sub_of_add_eq y.symm]

end
end Three.LineField
