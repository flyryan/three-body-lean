import RadialOrderMultiplicity

/-! Restriction of the scaled derivative to zero velocity determinant. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K : Type*} [Field K] {P : Body K} {w : K} {S : Subring K} {J : K → K}
    {D : UV K → UV K} {p f : UV K}
variable {k : Type*} [Field k] [CharZero K] {ι : k →+* K}
    (M : P.Model ι.range) (d : Newton P ι.range w D)
include M d


lemma restriction (a : P.Along ι.range J) (p : UV K) :
    radial P.x P.r (D p)=(quadratic P w)*byCoeff a.law (radial P.x P.r p) := by
  let j := radial P.x P.r
  let G := fun u => (quadratic P w)*byCoeff a.law u
  have u : Rule j (j ∘ D) := d.law.post j
  have v : Rule j (G ∘ j) := ((byCoeff_law a.law).scale (quadratic P w)).pre j
  have c' (x) : j (c x)=C x := at_c _ _ _ _
  have l : j P.wedge=0 := P.radial_wedge
  have t : j P.pairing=C P.inertia*X := P.radial_pair
  have f : j U=C P.x*X := at_u _ _ _
  have s : j UV.V=C P.r*X := at_v _ _ _
  suffices h : j ∘ D=G ∘ j from congrFun h p
  apply M.uvExt u v
  · intro x b;simp only [Function.comp_apply,G,d.base x b,c',byCoeff_C,a.base x b,map_zero,mul_zero]
  · simp only [Function.comp_apply,G,d.dx,map_mul,l,c',byCoeff_C,a.dx,map_zero,mul_zero,zero_mul]
  · simp only [Function.comp_apply,G,d.dr,map_mul,l,c',byCoeff_C,a.dr,map_zero,mul_zero,zero_mul]
  · simp only [Function.comp_apply,G,d.dy,map_sub,map_mul,map_add,c',s,t,byCoeff_C,a.dy,
      quadratic,←M.good.energy,map_neg]
    have j : C (w/P.inertia)*C P.inertia=C w := by rw [←map_mul,div_mul_cancel₀ _ M.good.ni]
    linear_combination C P.r*X*j
  · simp only [Function.comp_apply,G,d.dd,map_sub,map_mul,map_add,c',f,t,byCoeff_C,a.dd,
      quadratic,←M.good.energy]
    have j : C (w/P.inertia)*C P.inertia=C w := by rw [←map_mul,div_mul_cancel₀ _ M.good.ni]
    linear_combination -C P.x*X*j
  · simp only [Function.comp_apply,G,d.du,map_mul,l,f,map_neg,neg_zero,zero_mul,
      prodD (byCoeff_law a.law),byCoeff_C,a.dx,byCoeff_X,map_zero,mul_zero,add_zero]
  · simp only [Function.comp_apply,G,d.dv,map_mul,l,s,map_neg,neg_zero,zero_mul,
      prodD (byCoeff_law a.law),byCoeff_C,a.dr,byCoeff_X,map_zero,mul_zero,add_zero]


end
end Three.RadialOrder
