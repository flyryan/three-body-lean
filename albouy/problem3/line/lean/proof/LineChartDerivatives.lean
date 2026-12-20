import LineChartPair

/-! Construct the two derivations and the local ring at the second coordinate -/
namespace Three.LineChart
noncomputable section
open ZPlane LinePole LineField Polynomial
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] {j : K →+* L} {x z : L} {D Z U V : L → L} {φ : K[X] →+* E}


lemma atOrigin (K : Type*) [Field K] [CharZero K] :
    ∃ δ S, LineAgreement.Origin δ (coordinate K) S ∧ ∀ c, δ (scalar K c) = 0 := by
  let p : Prime (X : K[X]) := prime_X
  obtain ⟨δ,w,e⟩ := extend_rule (parameter K).inj (var_law.post (put K))
  refine ⟨δ,Locus.atPrime (put K) p,
    ⟨LineField.local_at (parameter K) p,w,?_,?_⟩,?_⟩
  · rw [coordinate,e,Function.comp_apply,derivative_X,map_one]
  · exact Locus.stable (parameter K).inj p w fun q => by
      rw [e,Function.comp_apply];exact Locus.image _ p (derivative q)
  intro c
  rw [scalar,RingHom.comp_apply,e,Function.comp_apply,derivative_C,map_zero]

lemma chart [CharZero K] {δ : K → K} (w : Law δ) :
    ∃ D Z, LineField.Chart (put K) D Z δ := by
  obtain ⟨D,u,r⟩ := extend_rule (parameter K).inj (var_law.post (put K))
  obtain ⟨Z,v,t⟩ := extend_rule (parameter K).inj ((byCoeff_law w).post (put K))
  exact ⟨D,Z,parameter K,u,v,w,r,t⟩

end
end Three.LineChart
