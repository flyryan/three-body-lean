import VelocityPlane
namespace Three.ZPlane
noncomputable section
open Polynomial
namespace UV
variable {K E : Type*} [Field K] [Field E] (φ : K[X] →+* E) (t : E)

def reverse : UV K →+* UV K := atPair c (-U) (-UV.V)
lemma reverse_c (x : K) : reverse (c x)=c x := at_c _ _ _ _
lemma reverse_u : reverse (U:UV K)= -U := at_u _ _ _
lemma reverse_v : reverse (UV.V:UV K)= -UV.V := at_v _ _ _

lemma reverse_reverse (p : UV K) : reverse (reverse p)=p := by
  have e : reverse.comp reverse=RingHom.id (UV K) := by
    apply ext
    · intro x;rw [RingHom.comp_apply,reverse_c,reverse_c];rfl
    · rw [RingHom.comp_apply,reverse_u,map_neg,reverse_u,neg_neg];rfl
    · rw [RingHom.comp_apply,reverse_v,map_neg,reverse_v,neg_neg];rfl
  exact DFunLike.congr_fun e p

lemma reverse_sky (p : UV K) :
    sky φ t (reverse p)=changeVar (RingHom.id E) (-1) (sky φ t p) := by
  have e : (sky φ t).comp reverse=
      (changeVar (RingHom.id E) (-1)).comp (sky φ t) := by
    apply ext
    · intro x;simp only [RingHom.comp_apply,reverse_c,sky,at_c,change_C,RingHom.id_apply]
    · simp [sky,at_u,reverse_u,change_X,change_C]
    · simp [sky,at_v,reverse_v,change_X,change_C]
  exact DFunLike.congr_fun e p

lemma reverse_coeff (p : UV K) (i) :
    (sky φ t (reverse p)).coeff i=(sky φ t p).coeff i*(-1)^i := by
  rw [reverse_sky,change_coeff,RingHom.id_apply]

lemma reverse_degree (p : UV K) :
    (sky φ t (reverse p)).natDegree=(sky φ t p).natDegree := by
  have le (a : UV K) : (sky φ t (reverse a)).natDegree≤(sky φ t a).natDegree :=
    by rw [reverse_sky];exact change_le _ _ _
  exact le_antisymm (le _) (by simpa only [reverse_reverse] using le (reverse p))

lemma reverse_radial (x r : K) (p : UV K) :
    radial x r (reverse p)=changeVar (RingHom.id K) (-1) (radial x r p) := by
  have e : (radial x r).comp reverse=
      (changeVar (RingHom.id K) (-1)).comp (radial x r) := by
    apply ext
    · intro x;simp only [RingHom.comp_apply,reverse_c,radial,at_c,change_C,RingHom.id_apply]
    · simp [radial,at_u,reverse_u,change_X,change_C]
    · simp [radial,at_v,reverse_v,change_X,change_C]
  exact DFunLike.congr_fun e p
end UV

namespace Body
open UV
variable {K : Type*} [Field K] [CharZero K] {S : Subring K} {P : Body K}
  {D : UV K → UV K}

lemma Scaled.reverse (M : P.Model S) (d : P.Scaled S D) (p) :
    D (UV.reverse p)=UV.reverse (D p) := by
  have u : Rule UV.reverse (D ∘ UV.reverse) := d.law.pre UV.reverse
  have v : Rule UV.reverse (UV.reverse ∘ D) := d.law.post UV.reverse
  have w : UV.reverse P.wedge= -P.wedge := by
    simp only [wedge,map_sub,map_mul,reverse_c,reverse_u,reverse_v];ring
  have b : UV.reverse P.pairing= -P.pairing := by
    simp only [pairing,map_add,map_mul,reverse_c,reverse_u,reverse_v];ring
  suffices e : (D ∘ UV.reverse)=(UV.reverse ∘ D) from congrFun e p
  apply M.uvExt u v
  · intro a m;simp only [Function.comp_apply,reverse_c,d.base _ m,map_zero]
  all_goals
    simp only [Function.comp_apply,reverse_c,reverse_u,reverse_v,d.law.neg,
      d.dx,d.dr,d.dy,d.dd,d.du,d.dv,map_mul,map_sub,map_neg,w,b]
    ring

end Body
end
end Three.ZPlane
