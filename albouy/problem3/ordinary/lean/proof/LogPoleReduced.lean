import LogPoleCoeff

/-! A reduced denominator stays reduced after adjoining velocity variables. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {S : Subring E} {D : UV E → UV E}
  {u v x y a b t z : E} {p f : UV E}
open MvPolynomial


lemma ideal_radical (a : u∈S) (r : Reduced S u) :
    (Ideal.span ({⟨u,a⟩}:Set S)).IsRadical := by
  intro x h
  obtain ⟨n,e⟩ := Ideal.mem_radical_iff.mp h
  rw [Ideal.mem_span_singleton] at e ⊢
  exact multiple_iff.mp (r x.property _ (multiple_iff.mpr e))

lemma chart_reduced (a : u∈S) (j : u≠0) (r : Reduced S u) : Reduced (charts S) (C u) := by
  let i : S := ⟨u,a⟩
  let I := Ideal.span ({i}:Set S)
  let φ := Ideal.Quotient.mk I
  let _z : IsReduced (S ⧸ I) := I.isRadical_iff_quotient_reduced.mp (ideal_radical a r)
  intro p k n e
  obtain ⟨x,rfl⟩ := k
  obtain ⟨_,⟨y,rfl⟩,h⟩ := e
  have s : x^n=C i*y := by
    apply MvPolynomial.map_injective S.subtype (fun _ _ t => Subtype.ext t)
    rw [map_pow,map_mul,map_C]
    exact h
  have l : φ i=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton i))
  have g : MvPolynomial.map φ x=0 := by
    apply IsNilpotent.eq_zero
    refine ⟨n,?_⟩
    rw [←map_pow,s,map_mul,map_C,l,map_zero,zero_mul]
  refine ⟨C u⁻¹*MvPolynomial.map S.subtype x,?_,by
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ j,map_one,one_mul]⟩
  apply chart_of_coeff
  intro t
  have b := congrArg (fun q : UV (S ⧸ I) => q.coeff t) g
  rw [coeff_map] at b
  change φ (x.coeff t)=0 at b
  have y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp b)
  obtain ⟨c,f⟩ := y
  rw [coeff_C_mul,coeff_map,f,map_mul,show S.subtype i=u from rfl,
      ←mul_assoc,inv_mul_cancel₀ j,one_mul]
  exact c.property

end
end Three.LogPole
