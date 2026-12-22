import LocusPrime

/-! Transfer Noetherianity from the ordinary localization. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}
variable (j : Function.Injective i) (h : Prime p)
include j h


lemma noetherian [IsNoetherianRing A] : IsNoetherianRing (atPrime i h) := by
  let I := Ideal.span {p}
  let _ : I.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  let L := Localization.AtPrime I
  let g : A →+* atPrime i h := i.codRestrict _ (image i h)
  have w (x : I.primeCompl) : IsUnit (g x) := by
    have e : ¬p∣(x:A) := fun t => x.2 (Ideal.mem_span_singleton.mpr t)
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,inverse j h e⟩,Subtype.ext (mul_inv_cancel₀ (nz j e))⟩
  let _ := IsLocalization.isNoetherianRing I.primeCompl L (inferInstance : IsNoetherianRing A)
  apply isNoetherianRing_of_surjective _ _ (IsLocalization.lift (S:=L) w)
  rintro ⟨x,a,b,l,e⟩
  let v : I.primeCompl := ⟨b,fun hx => l (Ideal.mem_span_singleton.mp hx)⟩
  refine ⟨IsLocalization.mk' L a v,?_⟩
  have y := congrArg (IsLocalization.lift (S:=L) w) (IsLocalization.mk'_spec L a v)
  rw [map_mul,IsLocalization.lift_eq,IsLocalization.lift_eq] at y
  exact Subtype.ext (mul_right_cancel₀ (nz j l) ((congrArg Subtype.val y).trans e.symm))

end
end Three.Locus
