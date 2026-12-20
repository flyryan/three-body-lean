import VelocityExclude

/-! The missing determinant line is precisely the kernel of
radial specialization. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial UV
variable {K : Type*} [Field K] {P : Body K}

lemma Good.wedge_dvd (g : P.Good) {p : UV K} (z : radial P.x P.r p=0) :
    P.wedge∣p := by
  let η := eval₂RingHom (c : K →+* UV K) (c P.x⁻¹*U)
  let σ := η.comp (radial P.x P.r)
  have b : c P.x*c P.x⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ g.xx,map_one]
  have a (x) : σ (c x)=c x := by
    simp only [σ,η,radial,RingHom.comp_apply,at_c,coe_eval₂RingHom,eval₂_C]
  have u : σ U=U := by
    simp only [σ,η,radial,RingHom.comp_apply,at_u,coe_eval₂RingHom,eval₂_mul,eval₂_C,eval₂_X]
    rw [←mul_assoc,b,one_mul]
  have v : UV.V-σ UV.V=P.wedge*(-c P.x⁻¹) := by
    simp only [σ,η,radial,RingHom.comp_apply,at_v,coe_eval₂RingHom,eval₂_mul,eval₂_C,eval₂_X,wedge]
    linear_combination -UV.V*b
  have f (i) : P.wedge∣MvPolynomial.X i-σ (MvPolynomial.X i) := by
    fin_cases i
    · change P.wedge∣U-σ U
      rw [u,sub_self];exact dvd_zero _
    · exact ⟨_,v⟩
  have e : P.wedge∣p-σ p := by
    clear z
    induction p using MvPolynomial.induction_on with
    | C x =>
      change P.wedge∣c x-σ (c x)
      rw [a,sub_self];exact dvd_zero _
    | add p q h l =>
      rw [map_add,add_sub_add_comm];exact dvd_add h l
    | mul_X p i h =>
      rw [map_mul,show p*MvPolynomial.X i-σ p*σ (MvPolynomial.X i)=
        (p-σ p)*MvPolynomial.X i+σ p*(MvPolynomial.X i-σ (MvPolynomial.X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (f i) _)
  rwa [show σ p=0 by rw [show σ p=η (radial P.x P.r p) from rfl,z,map_zero],sub_zero] at e

lemma Good.wedge_ne (g : P.Good) : P.wedge≠0 := by
  intro e
  have v := DFunLike.congr_arg (atPair (RingHom.id K) 0 1) e
  rw [wedge,map_sub,map_mul,map_mul,at_c,at_c,at_u,at_v,RingHom.id_apply,
    RingHom.id_apply,mul_zero,mul_one,zero_sub,map_zero] at v
  exact neg_ne_zero.mpr g.xx v

lemma Good.polar_degree (g : P.Good) : (polar P.wedge).natDegree=1 := by
  have e : polar P.wedge=C (C P.r-C P.x*X)*X := by
    simp only [polar,wedge,at_u,at_v,map_mul,map_sub,at_c,RingHom.comp_apply];ring
  have n : C P.r-C P.x*X≠0 := by
    intro a
    have f := congrArg (fun p : K[X] => p.coeff 1) a
    simp [coeff_C,g.xx] at f
  rw [e,natDegree_C_mul n,natDegree_X]

end
end Three.ZPlane.Body
