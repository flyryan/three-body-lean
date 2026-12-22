import LineKineticFree

/-! A nonzero velocity variation which fixes both positions -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {φ : K[X] →+* E} {ι : ℂ →+* K} {ρ : E →+* L} {β : K} {D Z : E → E} {δ : K → K}


open LineNormals

lemma vary [CharZero E] [CharZero L] {e : E →+* L} {u : L}
    (y : ¬ AlgebraicOver e u) :
    ∃ W : L → L, Law W ∧ (∀ f, W (e f) = 0) ∧ W u = 1 := by
  obtain ⟨i,k,o⟩ := LineChart.embed y
  obtain ⟨U,v,h,t⟩ := (LineChart.parameter E).variable_deriv
  obtain ⟨W,w,g⟩ := extend_rule i.injective (v.post i)
  refine ⟨W,w,fun f => ?_,?_⟩
  · rw [←k,scalar,RingHom.comp_apply,g,Function.comp_apply,t,map_zero]
  rw [←o,coordinate,g,Function.comp_apply,h,map_one]

def Mobile (j : ℂ →+* L) (x z p q : L) :=
  ∃ W : L → L, Law W ∧ (∀ c, W (j c) = 0) ∧ W x = 0 ∧ W z = 0 ∧ W (p/q) ≠ 0

theorem mobile [CharZero L] (f : LineChart.Free j x z)
    (l : Laws j x z p q F b (ray a r) (ray w s) (ray (a+w) t))
    (y : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (v : p ≠ 0) (u : q ≠ 0) : Mobile j x z p q := by
  obtain ⟨i,e,m⟩ := f.exists_pair
  obtain ⟨W,h,g,k⟩ := vary (exclude m l y ar as₀ at₀ v u)
  refine ⟨W,h,fun c => ?_,?_,?_,by rw [k];exact one_ne_zero⟩
  · rw [←m.lower,←m.upper,g]
  · rw [←m.main,g]
  rw [←m.origin,←m.upper,g]

end
end Three.LineKinetic
