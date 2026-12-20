import LineConstantsDilation

/-! A changing shape leaves a velocity variation at fixed positions and all specified constants -/
namespace Three.LineConstants
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {i : ℂ →+* K} {j : K →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


theorem changing (m : Motion i j x z p q F 0 a w r s t)
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : p*z-q*x ≠ 0) : Varies j x z p q := by
  obtain ⟨V,v,h,g⟩ := (LineChart.parameter L).lift m.1.law
  obtain ⟨Y,y,z₀,f⟩ := (LineChart.parameter L).variable_deriv
  let j₀ := (scalar L).comp j
  have d : Motion i j₀ (scalar L x) (scalar L z) (scalar L p) (scalar L q) V 0 a w r s t := by
    refine ⟨LineZero.map_laws (i := scalar L) m.1 v g,fun c => ?_⟩
    exact (g (j c)).trans (by rw [m.2,map_zero,map_zero])
  have o := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr e
  have l := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr n
  have a₀ := (map_ne_zero_iff (scalar L) (scalar L).injective).mpr k
  rw [map_sub,map_mul,map_mul] at a₀
  exact descend (dilation (l := coordinate L) (U := Y) d u ar as₀ at₀ o l a₀
    ⟨y,z₀,h,fun c => f _,f x,f z⟩ (fun c => f (j c)))

theorem either (m : Motion i j x z p q F b a w r s t)
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : LineChart.Free j x z ∨ b = 0 ∧ p*z-q*x ≠ 0) :
    Varies j x z p q := by
  rcases k with g|⟨rfl,g⟩
  · exact varies g m u ar as₀ at₀ e n
  exact changing m u ar as₀ at₀ e n g

end
end Three.LineConstants
