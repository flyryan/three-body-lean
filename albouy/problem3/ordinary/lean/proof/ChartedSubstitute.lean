import BranchFinal

/-! Substituting both velocity variables divided by the same scalar. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}


def subUV (ι : K →+* L) (b : L) : UV K →+* UV L :=
  atPair (c.comp ι) (c b⁻¹*U) (c b⁻¹*UV.V)

lemma sub_c (ι : K →+* L) (b : L) (x : K) : subUV ι b (c x)=c (ι x) :=
  at_c _ _ _ _

lemma sub_u (ι : K →+* L) (b : L) : subUV ι b U=c b⁻¹*U := at_u _ _ _
lemma sub_v (ι : K →+* L) (b : L) : subUV ι b UV.V=c b⁻¹*UV.V := at_v _ _ _

lemma undo (ι : K →+* L) (n : b≠0) :
    (atPair c (c b*U) (c b*UV.V)).comp (subUV ι b)=MvPolynomial.map ι := by
  apply UV.ext
  · intro x
    rw [RingHom.comp_apply,sub_c,at_c,MvPolynomial.map_C]
  · rw [RingHom.comp_apply,sub_u,map_mul,at_c,at_u,←mul_assoc,
      ←map_mul,inv_mul_cancel₀ n,map_one,one_mul,MvPolynomial.map_X]
  · rw [RingHom.comp_apply,sub_v,map_mul,at_c,at_v,←mul_assoc,
      ←map_mul,inv_mul_cancel₀ n,map_one,one_mul,MvPolynomial.map_X]

lemma sub_injective (ι : K →+* L) (n : b≠0) : Function.Injective (subUV ι b) := by
  apply Function.Injective.of_comp (f:=atPair c (c b*U) (c b*UV.V))
  rw [←RingHom.coe_comp,undo ι n]
  exact MvPolynomial.map_injective ι ι.injective

end
end Three.Charted
