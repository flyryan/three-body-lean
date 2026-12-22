import LineZeroExtension

/-! Zero-energy changing shape forces velocity freedom in the original field -/
namespace Three.LineZero
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals LineDilation Polynomial
variable {L T : Type*} [Field L] [Field T] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {i : L →+* T} {Y : T → T}


theorem changing [CharZero L] (h : Laws j x z p q F 0 (ray a r) (ray w s) (ray (a+w) t))
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : p*z-q*x ≠ 0) : Mobile j x z p q := by
  obtain ⟨V,Y,d,m⟩ := free_factor h
  have v := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr e
  have l := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr n
  have y := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr k
  rw [map_sub,map_mul,map_mul] at y
  exact LineZero.descend (LineDilation.changing d u ar as₀ at₀ v l y m)

theorem either [CharZero L] (h : Laws j x z p q F b (ray a r) (ray w s) (ray (a+w) t))
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : LineChart.Free j x z ∨ b = 0 ∧ p*z-q*x ≠ 0) :
    Mobile j x z p q := by
  rcases k with g|⟨rfl,g⟩
  · exact LineKinetic.mobile g h u ar as₀ at₀ e n
  exact changing h u ar as₀ at₀ e n g

end
end Three.LineZero
