import RadialBulk

/-! Momentum translations preserving the entire relative velocity
of any selected edge. The kinetic quadratic form is positive on
each nonzero translation direction. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial

variable (m : Data) (u v : ℝ) (t : V Phase)
def first := (m.m₁⁻¹+m.m₂⁻¹)*u-m.m₂⁻¹*v
def second := (m.m₂⁻¹+m.m₃⁻¹)*v-m.m₂⁻¹*u
def coef := u*first m u v+v*second m u v
def kick := m.impulse (sc u • t) (sc v • t)
def along := sc u • Xcol + sc v • Ycol

lemma kick_law : Law (kick m u v t) := m.impulse_law _ _
lemma kick1 : kick m u v t ∘ edgeV .x=sc (first m u v) • t := by
  rw [kick,m.impulse_ve1,smul_smul,smul_smul,←sub_smul,c11,c12,first,map_sub,map_mul,map_mul]
lemma kick2 : kick m u v t ∘ edgeV .y=sc (second m u v) • t := by
  rw [kick,m.impulse_ve2,smul_smul,smul_smul,←sub_smul,c22,c12,second,map_sub,map_mul,map_mul]

lemma pick (e : Edge) : ∃ u v : ℝ, 0<u ∧ ∀ t, kick m u v t ∘ edgeV e=0 := by
  cases e with
  | x =>
    refine ⟨m.m₂⁻¹,m.m₁⁻¹+m.m₂⁻¹,inv_pos.mpr m.h₂,?_⟩
    intro z
    rw [kick1,first,mul_comm,sub_self,map_zero,zero_smul]
  | y =>
    refine ⟨m.m₂⁻¹+m.m₃⁻¹,m.m₂⁻¹,add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃),?_⟩
    intro z
    rw [kick2,second,mul_comm,sub_self,map_zero,zero_smul]
  | z =>
    refine ⟨m.m₃⁻¹,-m.m₁⁻¹,inv_pos.mpr m.h₃,?_⟩
    intro z
    rw [zvel,dif_add (kick_law _ _ _ _),kick1,kick2,←add_smul,←map_add,
      show first m m.m₃⁻¹ (-m.m₁⁻¹)+second m m.m₃⁻¹ (-m.m₁⁻¹)=0 from by
        unfold first second;ring,map_zero,zero_smul]

lemma positive (a : 0<u) : 0<coef m u v := by
  have e : coef m u v=m.m₁⁻¹*u^2+m.m₂⁻¹*(u-v)^2+m.m₃⁻¹*v^2 := by
    unfold coef first second
    ring
  rw [e]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr m.h₁) (pow_pos a _))
      (mul_nonneg (inv_pos.mpr m.h₂).le (_root_.sq_nonneg _)))
    (mul_nonneg (inv_pos.mpr m.h₃).le (_root_.sq_nonneg _))

lemma unchanged (a b) : m.impulse a b ∘ along u v=0 := by
  rw [along,dif_add (m.impulse_law _ _),m.impulse_scalar,m.impulse_scalar,
    show m.impulse a b ∘ Xcol=0 from m.fixed_col _ _ _,
    show m.impulse a b ∘ Ycol=0 from m.fixed_col _ _ _,smul_zero,smul_zero,zero_add]

lemma angle (ℓ) : kick m u v t ∘ m.errL ℓ=along u v ×₃ t := by
  rw [kick,m.jShift,along,cross_scaled,cross_scaled,sum_cross,scaled_cross,scaled_cross]

lemma twice (h) :
    let z := along u v
    let D := kick m u v z
    D (D (m.H-sc h))=sc (coef m u v)*(z ⋆₃ z) := by
  let z := along u v
  let D := kick m u v z
  have d : Law D := kick_law _ _ _ _
  have fixed (c : ℝ) : D ∘ (sc c • z)=0 := by
    rw [dif_smul d,show D (sc c)=0 from m.impulse_const _ _ _,
      show D ∘ z=0 from unchanged _ _ _ _ _,zero_smul,smul_zero,zero_add]
  have k : D (m.H-sc h)=edgeV .x ⋆₃ (sc u • z)+edgeV .y ⋆₃ (sc v • z) :=
    m.impulse_H _ _ _
  change D (D (m.H-sc h))=_
  rw [k,d.add,dif_dot d,dif_dot d,fixed,fixed,dot_zero,dot_zero,add_zero,add_zero,
    show D ∘ edgeV .x=_ from kick1 _ _ _ z,show D ∘ edgeV .y=_ from kick2 _ _ _ z,
    mul_dot,mul_dot,dot_mul,dot_mul,coef,map_add,map_mul,map_mul]
  ring

#print axioms twice
end
end Three.RealPhase.Data.Radial
