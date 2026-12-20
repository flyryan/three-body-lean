import LineConstantsAxes

/-! Preserve all specified constants in the zero energy argument -/
namespace Three.LineConstants
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {i : ℂ →+* K} {j : K →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


theorem dilation (m : Motion i j x z p q F 0 a w r s t)
    (u : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (e : p ≠ 0) (n : q ≠ 0) (k : p*z-q*x ≠ 0)
    (f : LineDilation.Factor (j.comp i) x z l F U) (y : ∀ c, U (j c) = 0) :
    Varies j x z p q := by
  by_cases g : LineChart.Free j x z
  · exact varies g m u ar as₀ at₀ e n
  have v : Motion i j (l^2*x) (l^2*z) (p/l) (q/l) (LineDilation.rescale l F) 0 a w r s t :=
    ⟨LineDilation.scale m.1 f.rigid f.ne,fun c => by rw [LineDilation.rescale,m.2,mul_zero]⟩
  obtain ⟨W,c,d,b,g₀,h⟩ := varies (rank m n k f y) v
    u ar as₀ at₀ (div_ne_zero e f.ne) (div_ne_zero n f.ne)
  obtain ⟨i₀,o⟩ := recover m n k g c d (LineDilation.position c f.ne b g₀)
  rw [LineDilation.unchanged l f.ne] at h
  exact ⟨W,c,d,i₀,o,h⟩

omit [CharZero K] [CharZero L] in
lemma descend {T : Type*} [Field T] {i₀ : L →+* T}
    (v : Varies (i₀.comp j) (i₀ x) (i₀ z) (i₀ p) (i₀ q)) : Varies j x z p q := by
  obtain ⟨Y,d,c,b,g,e⟩ := v
  rw [←map_div₀] at e
  obtain ⟨V,y,a,l⟩ := LineZero.restrict i₀ d e
  exact ⟨V,y,fun r => a _ (c r),a _ b,a _ g,by rw [l];exact one_ne_zero⟩

end
end Three.LineConstants
