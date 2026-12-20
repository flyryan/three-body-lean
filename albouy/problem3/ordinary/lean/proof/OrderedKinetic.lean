import SectionPrime

/-! The generic position field is an ordered subfield of an ultrapower
of the real numbers. This rules out isotropic velocities over this field. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)
lemma kinetic_sum :
    m.T=sc (2:ℝ)⁻¹ * (sc m.m₁⁻¹ * (m.P₁ ⋆₃ m.P₁)+
      sc m.m₂⁻¹ * ((m.P₁-m.P₂) ⋆₃ (m.P₁-m.P₂))+sc m.m₃⁻¹ * (m.P₂ ⋆₃ m.P₂)) := by
  change sc (2:ℝ)⁻¹*(edgeV .x ⋆₃ m.P₁+edgeV .y ⋆₃ m.P₂)=_
  rw [m.ve_one,m.ve_two,c11,c12,c22,map_add,map_add]
  simp only [sub_dot,mul_dot,dot_sub,dot_comm m.P₂ m.P₁]
  ring

lemma kpositivity {r : ℝ} (h : 0<r) : 0<constants r := by
  have t := Real.mul_self_sqrt h.le
  have p := (map_ne_zero_iff constants constants.injective).mpr (Real.sqrt_pos.mpr h).ne'
  rw [←t,map_mul]
  exact mul_self_pos.mpr p
lemma k_norm (x : V K) : 0≤x ⋆₃ x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
lemma k_strict (x : V K) (h : x≠0) : 0<x ⋆₃ x := by
  obtain ⟨i,h⟩ := exists_coord h
  have b := mul_self_pos.mpr h
  have a₀ := mul_self_nonneg (x 0)
  have a₁ := mul_self_nonneg (x 1)
  have a₂ := mul_self_nonneg (x 2)
  unfold dot3
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg b a₁) a₂
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos a₀ b) a₂
  · exact add_pos_of_nonneg_of_pos (add_nonneg a₀ a₁) b

lemma k_kin {a b c : K} (i : 0<a) (j : 0<b) (k : 0<c) (p q : V K)
    (e : a*(p ⋆₃ p)+b*((p-q) ⋆₃ (p-q))+c*(q ⋆₃ q)=0) : p=0 ∧ q=0 := by
  have u := mul_nonneg i.le (k_norm p)
  have v := mul_nonneg j.le (k_norm (p-q))
  have w := mul_nonneg k.le (k_norm q)
  constructor
  · by_contra n
    exact (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos i (k_strict p n)) v) w).ne' e
  · by_contra n
    exact (add_pos_of_nonneg_of_pos (add_nonneg u v) (mul_pos k (k_strict q n))).ne' e

lemma anisotropic (v : Vel K) (e : eval v m.system.kin=0) : v=0 := by
  let ψ := (eval v).comp ι
  have y (a) : ψ (sc a)=constants a := by rw [RingHom.comp_apply,embed_sc,eval_C]
  have eq : ψ m.T=0 := by rw [RingHom.comp_apply,m.embed_T];exact e
  rw [m.kinetic_sum,map_mul,map_add,map_add,map_mul,map_mul,map_mul,y,y,y,y,map_dot,
    map_dot,map_dot,map_subv] at eq
  obtain ⟨p,q⟩ := k_kin (kpositivity (inv_pos.mpr m.h₁)) (kpositivity (inv_pos.mpr m.h₂))
    (kpositivity (inv_pos.mpr m.h₃)) _ _ ((mul_eq_zero.mp eq).resolve_left
      (kpositivity (by norm_num)).ne')
  have u : ψ ∘ edgeV .x=0 := by rw [m.ve_one,map_subv,smap,smap,p,q,smul_zero,smul_zero,sub_zero]
  have w : ψ ∘ edgeV .y=0 := by rw [m.ve_two,map_subv,smap,smap,p,q,smul_zero,smul_zero,sub_zero]
  funext i
  rw [←(show eval v (X i)=v i from eval_X i),←embed_v]
  cases i with
  | inl i => exact congrFun u i
  | inr i => exact congrFun w i

lemma generic_forms : Nonempty (SpatialForms m.system.kin m.system.ang) := by
  have g := m.formsOver (RingHom.id K)
  have i : MvPolynomial.map (RingHom.id K)=RingHom.id (Poly K) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [map_C];rfl
    · intro r;rw [map_X];rfl
  unfold System.castT System.castL at g
  rw [i] at g
  exact ⟨g⟩

#print axioms anisotropic
end
end Three.RealPhase.Data
