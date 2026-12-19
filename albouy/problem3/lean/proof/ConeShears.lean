import ConeGeometry

/-! Shear variations. A shear need only annihilate G modulo T.
Taking velocity derivatives of the error Tν produces extra terms. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] (M : System R K)
    {G b : Poly K} {r : Edge}

lemma polar_cut (h : ∀ e, cut M.kin (M.shear e G)=0) (r e) :
    cut M.kin (M.Q r (M.vel e) G) + cut M.kin (M.Q e (M.vel r) G)=0 := by
  have a : cut M.kin (M.Q .x (M.vel .x) G)=0 := h .x
  have b : cut M.kin (M.Q .y (M.vel .y) G)=0 := h .y
  have z : cut M.kin (M.Q .z (M.vel .z) G)=0 := h .z
  rw [M.vz,M.Qz,M.Q_add,M.Q_add,map_add,map_add,map_add,a,b,zero_add,add_zero] at z
  have zz := (add_comm _ _).trans z
  cases r <;> cases e <;>
    simp only [M.vz,M.Qz,M.Q_add,map_add,a,b,add_zero,zero_add,z,zz]

lemma shear_same (r) {p q} (s : cut M.kin p=cut M.kin q) :
    cut M.kin (M.shear r p)=cut M.kin (M.shear r q) := by
  have k : M.shear r M.kin=0 := M.Qkin _ _
  obtain ⟨Y,l⟩ := project_cut (M.shearDer r).law (show M.kin∣M.shear r M.kin by rw [k];exact dvd_zero _)
  rw [←l.agree,s,l.agree]

lemma shear_zero (r) {p} (s : cut M.kin p=0) : cut M.kin (M.shear r p)=0 := by
  rw [M.shear_same r (s.trans (map_zero _).symm),(M.shearDer r).law.zero,map_zero]

lemma sV_cone (h : M.shear r G=M.kin*b) (e a) :
    cut M.kin (M.shear r (M.Vd e a G))=
    cut M.kin (M.Vd e (M.shear r ∘ a) G-M.B e r*M.Q r a G+(a ⋆₃ M.vel e)*b) := by
  have v := congrFun (M.SV r e a) G
  rw [bracket,h,prodD (M.velocityDer e a).law,M.Vkin] at v
  rw [sub_eq_iff_eq_add.mp v]
  simp only [map_add,map_mul,M.kinetic_zero,zero_mul,add_zero]

lemma sQ_cone (h : M.shear r G=M.kin*b) (e a) :
    cut M.kin (M.shear r (M.Q e a G))=cut M.kin (M.Q e (M.shear r ∘ a) G) := by
  have v := congrFun (M.SQ r e a) G
  rw [bracket,h,prodD (M.position e a).law,M.Qkin] at v
  rw [sub_eq_iff_eq_add.mp v]
  simp only [map_add,map_mul,M.kinetic_zero,map_zero,zero_mul,add_zero]

def slant (e r : Edge) (G : Poly K) := M.Vd e (M.vel r) G-M.Q r (M.q e) G

lemma sW_cone (h : M.shear r G=M.kin*b) (e) :
    cut M.kin (M.shear r (M.W e G))=
    cut M.kin (M.B r e*M.slant e r G+(M.q e ⋆₃ M.vel e)*b) := by
  rw [W,M.sV_cone h,M.Sq,M.V_scale,M.symmetric e r,slant,mul_sub]

lemma sTilt_cone (h : M.shear r G=M.kin*b)
    (u : ∀ e, cut M.kin (M.shear e G)=0) (e) :
    cut M.kin (M.shear r (M.tilt e G))=cut M.kin ((M.vel e ⋆₃ M.vel e)*b) := by
  rw [tilt,(M.shearDer r).law.sub,map_sub,M.sV_cone h,M.sQ_cone h,M.Sv,M.Sq,M.V_zero,
    M.Q_scale,M.symmetric e r]
  simp only [map_mul,map_sub,map_add,map_zero]
  linear_combination -cut M.kin (M.B r e) * M.polar_cut u r e

lemma sSlant_cone (h : M.shear r G=M.kin*b)
    (u : cut M.kin (M.shear r G)=0) (e) :
    cut M.kin (M.shear r (M.slant e r G))=cut M.kin ((M.vel e ⋆₃ M.vel r)*b) := by
  rw [slant,(M.shearDer r).law.sub,map_sub,M.sV_cone h,M.sQ_cone h,M.Sv,M.Sq,M.V_zero,
    M.Q_scale,dot_comm (M.vel r)]
  unfold shear at u
  simp only [map_mul,map_sub,map_add,map_zero,u,mul_zero,sub_zero,zero_add]

#print axioms sSlant_cone
end
end Three.System
