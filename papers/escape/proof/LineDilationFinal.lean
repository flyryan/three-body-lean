import LineDilationRecover

/-! A changing zero-energy shape forces velocity freedom even for dependent positions -/
namespace Three.LineDilation
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {L : Type*} [Field L] [CharZero L] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


theorem changing (h : Laws j x z p q F 0 (ray a r) (ray w s) (ray (a+w) t))
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : p*z-q*x ≠ 0)
    (f : Factor j x z l F U) : Mobile j x z p q := by
  by_cases y : LineChart.Free j x z
  · exact mobile y h u ar as₀ at₀ e n
  obtain ⟨W,c,d,b,g,m⟩ := mobile (rank h f n k) (scale h f.rigid f.ne)
    u ar as₀ at₀ (div_ne_zero e f.ne) (div_ne_zero n f.ne)
  obtain ⟨i,o⟩ := recover h n k y c d (position c f.ne b g)
  rw [unchanged l f.ne] at m
  exact ⟨W,c,d,i,o,m⟩

end
end Three.LineDilation
