import LineZeroFinal

/-! Allow the physical constants to lie in a larger fixed field -/
namespace Three.LineConstants
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {i : ℂ →+* K} {j : K →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


def Motion (i : ℂ →+* K) (j : K →+* L) (x z p q : L) (F : L → L)
    (b a w : ℂ) (r s t : ℝ) :=
  Laws (j.comp i) x z p q F b (ray a r) (ray w s) (ray (a+w) t) ∧ ∀ c, F (j c) = 0

def Varies (j : K →+* L) (x z p q : L) :=
  ∃ W : L → L, Law W ∧ (∀ c, W (j c) = 0) ∧ W x = 0 ∧ W z = 0 ∧ W (p/q) ≠ 0

variable {v : FieldOf K →+* L} {e : FieldOf (FieldOf K) →+* L}

omit [CharZero K] [CharZero L] in
lemma images (m : Placed j x z v e) (i : ℂ →+* K) :
    Images (j.comp i) x z (put (FieldOf K)) ((scalar K).comp i) (coordinate K) e := by
  refine ⟨fun c => ?_,m.main,?_⟩
  · exact (m.upper _).trans (m.lower (i c))
  exact (m.upper _).trans m.origin

theorem varies (u : LineChart.Free j x z)
    (m : Motion i j x z p q F b a w r s t) (y : LineNormals.independent a w)
    (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (ne : p ≠ 0) (n : q ≠ 0) : Varies j x z p q := by
  obtain ⟨v,e,h⟩ := u.exists_pair
  obtain ⟨δ,S,o,k⟩ := atOrigin K
  obtain ⟨d,g,l⟩ := chart o.law
  let ι := (scalar K).comp i
  have fixed : ∀ c, δ (ι c) = 0 := fun c => k _
  have b₀ := LineNormals.good ι fixed o.dz (fixed b) y ar as₀ at₀
  have a₀ := h.rule o k l m.1.time_law
    (fun c => by rw [time,m.2,mul_zero]) (m.1.second n) (m.1.first n)
  have i₀ := transport (images h i) m.1 l b₀ ne n a₀
  have j₀ := LineMinimal.transcendence l o ι fixed (fixed b) y ar as₀ at₀ i₀ (div_ne_zero ne n)
  obtain ⟨W,g,c,p₀⟩ := LineKinetic.vary j₀
  refine ⟨W,g,fun c₀ => ?_,?_,?_,by rw [p₀];exact one_ne_zero⟩
  · rw [←h.lower,←h.upper,c]
  · rw [←h.main,c]
  rw [←h.origin,←h.upper,c]

end
end Three.LineConstants
