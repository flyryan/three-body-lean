import LineKineticRatio

/-! The velocity ratio is transcendental over the embedded position field -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {φ : K[X] →+* E} {ι : ℂ →+* K} {ρ : E →+* L} {β : K} {D Z : E → E} {δ : K → K}


open LineNormals
abbrev Lower := FieldOf ℂ
abbrev Plane := FieldOf Lower

lemma actual {i : Lower →+* L} {e : Plane →+* L} (u : Placed j x z i e) :
    Images j x z (put Lower) (scalar ℂ) (coordinate ℂ) e := by
  refine ⟨fun c => ?_,u.main,?_⟩
  · exact (u.upper _).trans (u.lower c)
  exact (u.upper _).trans u.origin

theorem exclude [CharZero L] {i : Lower →+* L} {e : Plane →+* L}
    (m : Placed j x z i e)
    (l : Laws j x z p q F b (ray a r) (ray w s) (ray (a+w) t))
    (y : independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (v : p ≠ 0) (u : q ≠ 0) : ¬ AlgebraicOver e (p/q) := by
  obtain ⟨δ,S,o,k⟩ := atOrigin ℂ
  obtain ⟨d,g,h⟩ := chart o.law
  have z := good (scalar ℂ) k o.dz (k b) y ar as₀ at₀
  have a₀ := m.rule o k h l.time_law l.constant (l.second u) (l.first u)
  have i₀ := transport (actual m) l h z v u a₀
  exact LineMinimal.transcendence h o (scalar ℂ) k (k b) y ar as₀ at₀ i₀ (div_ne_zero v u)

end
end Three.LineKinetic
