import LineZeroRetract

/-! Carry the Newton law to a field extension with one extra constant of physical time -/
namespace Three.LineZero
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal LineKinetic LineNormals LineDilation Polynomial
variable {L T : Type*} [Field L] [Field T] {j : ℂ →+* L} {x z p q l : L} {F U W : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ} {i : L →+* T} {Y : T → T}


lemma map_laws (d : Laws j x z p q F b A B R) (v : Law Y)
    (e : ∀ f, Y (i f) = i (F f)) :
    Laws (i.comp j) (i x) (i z) (i p) (i q) Y b A B R := by
  refine ⟨v,fun c => ?_,?_,?_,?_,?_,?_⟩
  · rw [RingHom.comp_apply,e,d.fixed,map_zero]
  · rw [e,d.xdot,map_mul,map_ofNat]
  · rw [e,d.zdot,map_mul,map_ofNat]
  · rw [←map_mul,d.energy]
    simp only [LineKinetic.value,map_add,map_sub,map_mul,map_inv₀,RingHom.comp_apply]
  · rw [e,d.pdot]
    simp only [dz,map_add,map_sub,map_mul,map_inv₀,map_pow,map_ofNat,RingHom.comp_apply]
  rw [e,d.qdot]
  simp only [dx,map_add,map_sub,map_mul,map_inv₀,map_pow,map_ofNat,map_neg,RingHom.comp_apply]

lemma free_factor [CharZero L] (d : Laws j x z p q F b A B R) :
    ∃ V Y, Laws ((scalar L).comp j) (scalar L x) (scalar L z) (scalar L p)
      (scalar L q) V b A B R ∧
    Factor ((scalar L).comp j) (scalar L x) (scalar L z) (coordinate L) V Y := by
  obtain ⟨V,v,m,k⟩ := (LineChart.parameter L).lift d.law
  obtain ⟨Y,y,u,g⟩ := (LineChart.parameter L).variable_deriv
  exact ⟨V,Y,map_laws d v k,y,u,m,fun c => g (j c),g x,g z⟩

end
end Three.LineZero
