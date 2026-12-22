import ConeShears

/-! Cancellation of the transverse multipliers.  The oblique
combination, rather than W alone, is affine on every shear line. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] (M : System R K) {G : Poly K}

lemma oblique_shear (u : ∀ e, cut M.kin (M.shear e G)=0) (e r : Edge) :
    cut M.kin (M.shear r (M.oblique e G))=cut M.kin (M.B r e*
      ((M.vel e ⋆₃ M.vel e)*M.slant e r G-(M.vel e ⋆₃ M.vel r)*M.tilt e G)) := by
  obtain ⟨b,h⟩ := cut_zero.mp (u r)
  have d := (M.shearDer r).law
  rw [oblique,d.sub,prodD d,prodD d,dif_sq d,dif_dot d,M.Sv,M.Sq,dot_zero,dot_zero,
    mul_dot,dot_comm (M.vel r)]
  simp only [map_add,map_mul,map_sub,map_zero,M.sW_cone h,M.sTilt_cone h u]
  ring

lemma oblique_self (u : ∀ e, cut M.kin (M.shear e G)=0) (e : Edge) :
    cut M.kin (M.shear e (M.oblique e G))=0 := by
  rw [M.oblique_shear u,slant,tilt,sub_self,mul_zero,map_zero]

lemma oblique_twice (u : ∀ e, cut M.kin (M.shear e G)=0) (e r : Edge) :
    cut M.kin (M.shear r (M.shear r (M.oblique e G)))=0 := by
  obtain ⟨b,h⟩ := cut_zero.mp (u r)
  have d := (M.shearDer r).law
  rw [M.shear_same r (M.oblique_shear u e r),prodD d,(M.shearDer r).B0,d.sub,
    prodD d,prodD d,dif_sq d,dif_dot d,M.Sv,M.Sv,dot_zero,zero_dot]
  simp only [map_add,map_mul,map_sub,map_zero,M.sSlant_cone h (u r),M.sTilt_cone h u]
  ring

lemma normal_twice (u : ∀ e, cut M.kin (M.shear e G)=0) (e r : Edge) :
    cut M.kin (M.normal e r (M.normal e r (M.oblique e G)))=0 := by
  have d := (M.normalDer e r).law
  have l (a : Edge) (k : a=e ∨ a=r) : cut M.kin (M.normal e r (M.shear a (M.oblique e G)))=0 := by
    rw [normal,map_sub,map_mul,map_mul,M.commute e a,M.shear_zero a (M.oblique_self u e),mul_zero,sub_zero]
    rcases k with h|t
    · rw [h,M.shear_zero r (M.oblique_self u e),mul_zero]
    · rw [t,M.oblique_twice u,mul_zero]
  change cut M.kin (M.normal e r (M.factor e r*M.shear r (M.oblique e G)-
     M.mixed e r*M.shear e (M.oblique e G)))=0
  rw [d.sub,prodD d,prodD d,M.Nfactor,M.Nmixed]
  simp only [map_add,map_sub,map_mul,l r (Or.inr rfl),l e (Or.inl rfl),map_zero,zero_mul,mul_zero,add_zero,sub_zero]

#print axioms normal_twice
end
end Three.System
