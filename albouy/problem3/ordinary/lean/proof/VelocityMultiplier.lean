import VelocityRadial

/-! On L = 0 the remaining scalar cofactor is an integer
multiple of the derivative of L. Neither a square-root choice
nor an irreducibility test for α²-w is required. -/
namespace Three.ZPlane
noncomputable section
open Polynomial UV
variable {K : Type*} [Field K]

lemma scalar_order {β p : K[X]} {J : K[X] → K[X]} {T a : K} (j : Law J)
    (deg : β.natDegree=2) (rate : J β=C T)
    (e : β*J p=C a*p) (n : p≠0) :
    ∃ m : ℕ, a=(m:K)*T ∧ 2*m≤p.natDegree := by
  induction z : p.natDegree using Nat.strong_induction_on generalizing p a with
  | ind k ih =>
    by_cases b : a=0
    · exact ⟨0,by simp [b],by simp⟩
    have w : β∣p := by
      refine ⟨C a⁻¹*J p,?_⟩
      rw [mul_left_comm, e,←mul_assoc,←map_mul,inv_mul_cancel₀ b,map_one,one_mul]
    obtain ⟨u,rfl⟩ := w
    have v := left_ne_zero_of_mul n
    have r := right_ne_zero_of_mul n
    rw [natDegree_mul v r,deg] at z
    have g : β*J u=C (a-T)*u := by
      apply mul_left_cancel₀ v
      rw [prodD j,rate] at e
      rw [map_sub]
      linear_combination e
    obtain ⟨m,h,t⟩ := ih u.natDegree (by omega) g r rfl
    refine ⟨m+1,?_,by omega⟩
    rw [Nat.cast_succ];linear_combination h

namespace Body
variable {P : Body K} {S : Subring K} {D : UV K → UV K} {J : K → K}

lemma Good.energy (g : P.Good) : P.inertia*P.w=P.speed := by
  rw [mul_comm,w,mul_comm _ P.inertia,mul_div_cancel₀ _ g.ni]
  rfl

lemma radial_wedge (P : Body K) : radial P.x P.r P.wedge=0 := by
  simp only [wedge,radial,map_sub,map_mul,at_u,at_v,at_c];ring

lemma radial_pair (P : Body K) : radial P.x P.r P.pairing=C P.inertia*X := by
  simp only [pairing,inertia,radial,map_add,map_mul,at_u,at_v,at_c];ring

variable [CharZero K]

lemma Scaled.radial_motion (M : P.Model S) (d : P.Scaled S D)
    (a : P.Along S J) (p : UV K) :
    radial P.x P.r (D p)=P.beta*byCoeff a.law (radial P.x P.r p) := by
  let j := radial P.x P.r
  let G := fun u => P.beta*byCoeff a.law u
  have u : Rule j (j ∘ D) := d.law.post j
  have v : Rule j (G ∘ j) := ((byCoeff_law a.law).scale P.beta).pre j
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
  · simp only [Function.comp_apply,G,d.dy,map_sub,map_mul,c',s,t,byCoeff_C,a.dy,
      beta,←M.good.energy,map_neg]
    ring
  · simp only [Function.comp_apply,G,d.dd,map_sub,map_mul,c',f,t,byCoeff_C,a.dd,
      beta,←M.good.energy]
    ring
  · simp only [Function.comp_apply,G,d.du,map_mul,l,f,map_neg,neg_zero,zero_mul,
      prodD (byCoeff_law a.law),byCoeff_C,a.dx,byCoeff_X,map_zero,mul_zero,add_zero]
  · simp only [Function.comp_apply,G,d.dv,map_mul,l,s,map_neg,neg_zero,zero_mul,
      prodD (byCoeff_law a.law),byCoeff_C,a.dr,byCoeff_X,map_zero,mul_zero,add_zero]

theorem Scaled.multiplier (M : P.Model S) (d : P.Scaled S D) {p : UV K} {a : K}
    (n : radial P.x P.r p≠0) (e : D p=c a*p) :
    ∃ m : ℕ, a=(m:K)*P.torque ∧ 2*m≤(polar p).natDegree := by
  obtain ⟨J,h⟩ := M.along
  have v := d.radial_motion M h p
  rw [e,map_mul,show radial P.x P.r (c a)=C a from at_c _ _ _ _] at v
  obtain ⟨m,z,q⟩ := scalar_order (byCoeff_law h.law) beta_degree (h.beta_deriv M) v.symm n
  exact ⟨m,z,q.trans (radial_degree M.good.xx _ _)⟩

end Body
end
end Three.ZPlane
