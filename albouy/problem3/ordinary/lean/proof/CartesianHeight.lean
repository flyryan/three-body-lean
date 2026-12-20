import IntegralUnits

/-! Adjoining physical distances and their inverses preserves height
under contraction to the twelve ordinary polynomial coordinates. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

abbrev CartesianRing := MvPolynomial (Idx ⊕ Idx) ℝ
def cartIn : CartesianRing →+* Phase :=
  (MvPolynomial.map pos).comp (sumAlgEquiv ℝ Idx Idx).toRingHom

lemma cartIn_apply (p) :
    cartIn p=MvPolynomial.map pos (sumAlgEquiv ℝ Idx Idx p) := rfl

lemma cartIn_inj : Function.Injective cartIn := by
  intro a b e
  have i : Function.Injective pos := fun _ _ h => pos_inj (congrArg Subtype.val h)
  exact (sumAlgEquiv ℝ Idx Idx).injective (MvPolynomial.map_injective pos i e)

lemma cart_c (r : ℝ) : cartIn (C r)=sc r := by
  rw [cartIn_apply,sumAlgEquiv_C_inl,map_C];rfl
lemma cart_q (i : Idx) : cartIn (X (.inr i))=position i := by
  rw [cartIn_apply,sumAlgEquiv_X_inr,map_C];rfl
lemma cart_v (i : Idx) : cartIn (X (.inl i))=velocity i := by
  rw [cartIn_apply,sumAlgEquiv_X_inl,map_X];rfl
lemma cart_square (e : Edge) :
    cartIn ((sumAlgEquiv ℝ Idx Idx).symm (C (square e)))=rootVar e^2 := by
  rw [cartIn_apply,AlgEquiv.apply_symm_apply,map_C,rootVar,pow_two,←map_mul,ρ_pair]

section
local instance : Algebra CartesianRing Phase := cartIn.toAlgebra
lemma integral_cart (p) : IsIntegral CartesianRing (cartIn p) :=
  isIntegral_algebraMap (x:=p)
lemma integral_radius (e) : IsIntegral CartesianRing (rootVar e) := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [←cart_square]
  exact integral_cart _

lemma denom_cart (x) : x∈withDenom CartesianRing Phase := by
  apply whole
  · intro r; rw [←cart_c]; exact withDenom_of_integral (integral_cart _)
  · intro i; rw [←cart_q]; exact withDenom_of_integral (integral_cart _)
  · intro i; rw [←cart_v]; exact withDenom_of_integral (integral_cart _)
  · exact fun e => withDenom_of_integral (integral_radius e)
  · exact fun e => withDenom_of_inverse (integral_radius e) (inverses e)

theorem cart_height (I : Ideal Phase) : (I.comap cartIn).height=I.height :=
  integral_local_height CartesianRing cartIn_inj denom_cart I
end
#print axioms cart_height
end
end Three.RealPhase
