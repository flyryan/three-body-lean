import RealBranch

/-! Conjugate momenta and arbitrary first variations in a fixed configuration. -/
namespace Three
noncomputable section
section
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} {Z : R → S}
lemma map_subv (ψ : R →+* S) (x y : V R) :
    ψ ∘ (x-y) = ψ ∘ x - ψ ∘ y := funext fun _ => map_sub _ _ _
lemma Rule.dot3d (d : Rule φ Z) (x y : V R) :
    Z (x ⋆₃ y) = (Z ∘ x) ⋆₃ (φ ∘ y) + (φ ∘ x) ⋆₃ (Z ∘ y) := by
  simp only [dot3,Function.comp_apply,d.add,d.mul]
  ring
lemma Rule.cross3d (d : Rule φ Z) (x y : V R) :
    Z ∘ (x ×₃ y) = (Z ∘ x) ×₃ (φ ∘ y) + (φ ∘ x) ×₃ (Z ∘ y) := by
  funext i
  fin_cases i <;> simp [cross,d.sub,d.mul] <;> ring
lemma Rule.add3d (d : Rule φ Z) (x y : V R) :
    Z ∘ (x+y) = Z ∘ x + Z ∘ y := funext fun _ => d.add _ _
end

namespace RealPhase.Data
open MvPolynomial
variable (m : Data)
def c11 := sc (m.m₁⁻¹+m.m₂⁻¹)
def c12 := sc m.m₂⁻¹
def c22 := sc (m.m₂⁻¹+m.m₃⁻¹)
lemma det_unit : sc m.det⁻¹ * (m.c11*m.c22-m.c12*m.c12)=1 := by
  rw [c11,c12,c22,←map_mul,←map_mul,←map_sub,←map_mul,
    show (m.m₁⁻¹+m.m₂⁻¹)*(m.m₂⁻¹+m.m₃⁻¹)-m.m₂⁻¹*m.m₂⁻¹=m.det by unfold det; ring,
    inv_mul_cancel₀ m.det_pos.ne',map_one]

lemma ve_one : edgeV .x=m.c11 • m.P₁-m.c12 • m.P₂ := by
  funext i
  change edgeV .x i=m.c11*(sc m.det⁻¹*(m.c22*edgeV .x i+m.c12*edgeV .y i))-
    m.c12*(sc m.det⁻¹*(m.c12*edgeV .x i+m.c11*edgeV .y i))
  linear_combination -(edgeV .x i)*m.det_unit
lemma ve_two : edgeV .y=m.c22 • m.P₂-m.c12 • m.P₁ := by
  funext i
  change edgeV .y i=m.c22*(sc m.det⁻¹*(m.c12*edgeV .x i+m.c11*edgeV .y i))-
    m.c12*(sc m.det⁻¹*(m.c22*edgeV .x i+m.c12*edgeV .y i))
  linear_combination -(edgeV .y i)*m.det_unit

variable {R : Type} [CommRing R] {φ : Phase →+* R} {Z : Phase → R}
    (d : Rule φ Z) (c : ∀ r, Z (sc r)=0)
include d c
lemma dve_one : Z ∘ edgeV .x=φ m.c11 • (Z ∘ m.P₁)-φ m.c12 • (Z ∘ m.P₂) := by
  rw [m.ve_one]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,d.sub,d.mul,c11,c12,
    c,zero_mul,zero_add]
lemma dve_two : Z ∘ edgeV .y=φ m.c22 • (Z ∘ m.P₂)-φ m.c12 • (Z ∘ m.P₁) := by
  rw [m.ve_two]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,d.sub,d.mul,c22,c12,
    c,zero_mul,zero_add]

lemma variation_T : Z m.T=(φ ∘ edgeV .x) ⋆₃ (Z ∘ m.P₁)+(φ ∘ edgeV .y) ⋆₃ (Z ∘ m.P₂) := by
  have sy : (Z ∘ edgeV .x) ⋆₃ (φ ∘ m.P₁)+(Z ∘ edgeV .y) ⋆₃ (φ ∘ m.P₂)=
      (φ ∘ edgeV .x) ⋆₃ (Z ∘ m.P₁)+(φ ∘ edgeV .y) ⋆₃ (Z ∘ m.P₂) := by
    rw [m.dve_one d c,m.dve_two d c,m.ve_one,m.ve_two,map_subv,map_subv,smap,smap,smap,smap]
    simp only [sub_dot,mul_dot]
    rw [dot_comm (Z ∘ m.P₁) (φ ∘ m.P₁),dot_comm (Z ∘ m.P₂) (φ ∘ m.P₁),
      dot_comm (Z ∘ m.P₂) (φ ∘ m.P₂),dot_comm (Z ∘ m.P₁) (φ ∘ m.P₂)]
    ring
  have half : φ (sc (2:ℝ)⁻¹)*2=1 := by
    rw [←map_ofNat φ 2,←map_ofNat sc 2,←map_mul,←map_mul,inv_mul_cancel₀ (by norm_num),
      map_one,map_one]
  change Z (sc (2:ℝ)⁻¹*(_ ⋆₃ _+_ ⋆₃ _))=_
  rw [d.mul,c,zero_mul,zero_add,d.add,d.dot3d,d.dot3d,add_add_add_comm,sy,←two_mul,
    ←mul_assoc,half,one_mul]

lemma variation_U (q : ∀ i, Z (position i)=0) : Z m.U=0 := by
  have t (e) : Z (C (m.term e))=0 := by
    rw [term,map_mul]
    change Z (sc _*invVar e)=0
    rw [d.mul,c,inv_zero d (var_zero d q e),zero_mul,mul_zero,add_zero]
  have a (x y : domain) : (C (x+y):Phase)=C x+C y := (C : domain →+* Phase).map_add' x y
  rw [U,a,a,d.add,d.add,t,t,t,
    zero_add,zero_add]

lemma variation_H (q : ∀ i, Z (position i)=0) :
    Z m.H=(φ ∘ edgeV .x) ⋆₃ (Z ∘ m.P₁)+(φ ∘ edgeV .y) ⋆₃ (Z ∘ m.P₂) := by
  rw [H,d.sub,m.variation_U d c q,sub_zero,m.variation_T d c]

omit c in
lemma variation_L (q : ∀ i, Z (position i)=0) :
    Z ∘ m.L=(φ ∘ edgeP .x) ×₃ (Z ∘ m.P₁)+(φ ∘ edgeP .y) ×₃ (Z ∘ m.P₂) := by
  have h (e) : Z ∘ edgeP e=0 := by rw [←position_edge];exact funext (sides_zero d q _)
  rw [L,d.add3d,d.cross3d,d.cross3d,h,h,zero_cross,zero_cross,zero_add,zero_add]
end RealPhase.Data
end
end Three
