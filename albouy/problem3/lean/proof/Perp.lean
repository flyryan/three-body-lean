import Shears
import Testing

/-! A position shear perpendicular to a chosen relative velocity.
This is a derivation of the ambient phase algebra. -/
namespace Three
noncomputable section
open MvPolynomial
section geometry
variable {A : Type*} [CommRing A]

def transverse (u w : V A) := (u ⋆₃ u) • w - (u ⋆₃ w) • u
lemma transverse_dot (u w : V A) : transverse u w ⋆₃ u=0 := by
  rw [transverse,sub_dot,mul_dot,mul_dot,dot_comm w u];ring
lemma transverse_sq (u w : V A) :
    transverse u w ⋆₃ transverse u w=(u ⋆₃ u)*det2 u w := by
  rw [transverse,sub_dot,dot_sub,dot_sub,mul_dot,mul_dot,mul_dot,mul_dot,
    dot_mul,dot_mul,dot_mul,dot_mul,dot_comm w u,det2]
  ring
end geometry

namespace System
variable {R K : Type*} [Field R] [Field K] (M : System R K) {G : Poly K}

def factor (e _r : Edge) := M.B e e * (M.vel e ⋆₃ M.vel e)
def mixed (e r : Edge) := M.B r e * (M.vel e ⋆₃ M.vel r)
def normal (e r : Edge) (p : Poly K) :=
  M.factor e r*M.shear r p - M.mixed e r*M.shear e p

lemma normalDer (e r) : M.Der (M.normal e r) :=
  ((M.shearDer r).mul _).sub ((M.shearDer e).mul _)

lemma Nvel (e r t) : M.normal e r ∘ M.vel t=0 := by
  unfold normal
  rw [op_sub,op_scale,op_scale,M.Sv,M.Sv,smul_zero,smul_zero,sub_zero]

lemma Ndot (e r t s) : M.normal e r (M.vel t ⋆₃ M.vel s)=0 := by
  rw [dif_dot (M.normalDer e r).law,M.Nvel,M.Nvel,zero_dot,dot_zero,add_zero]
lemma Nfactor (e r) : M.normal e r (M.factor e r)=0 := by
  rw [factor,prodD (M.normalDer e r).law,(M.normalDer e r).B0,M.Ndot];ring
lemma Nmixed (e r) : M.normal e r (M.mixed e r)=0 := by
  rw [mixed,prodD (M.normalDer e r).law,(M.normalDer e r).B0,M.Ndot];ring
lemma Nq (e r t) : M.normal e r ∘ M.q t=
    M.factor e r • (M.B r t • M.vel r) - M.mixed e r • (M.B e t • M.vel e) := by
  unfold normal
  rw [op_sub,op_scale,op_scale,M.Sq,M.Sq]
lemma NNq (e r t) : M.normal e r ∘ (M.normal e r ∘ M.q t)=0 := by
  have l := (M.normalDer e r).law
  have k := (M.normalDer e r).B0
  rw [M.Nq,dif_sub l,dif_const_smul l (M.Nfactor e r),dif_const_smul l (M.Nmixed e r),
    dif_const_smul l (k _ _),dif_const_smul l (k _ _),M.Nvel,M.Nvel]
  simp

lemma Nself (e r) : M.normal e r ∘ M.q e=
    (M.B e e*M.B r e) • transverse (M.vel e) (M.vel r) := by
  rw [M.Nq,factor,mixed,transverse]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Nalpha (e r) : M.normal e r (M.q e ⋆₃ M.vel e)=0 := by
  rw [dif_dot (M.normalDer e r).law,M.Nself,M.Nvel,mul_dot,
    transverse_dot,dot_zero,mul_zero,zero_add]

lemma Nnorm (e) : (M.normal e e.other ∘ M.q e) ⋆₃ (M.normal e e.other ∘ M.q e)≠0 := by
  have n := mul_ne_zero (M.bn e e) (M.bn e.other e)
  rw [M.Nself,mul_dot,dot_mul,transverse_sq]
  exact mul_ne_zero n (mul_ne_zero n (mul_ne_zero (M.v2_ne e) (M.determinant e)))

variable [CharZero K]

lemma NdW (h : ∀ t, M.shear t G=0) (d : M.D G=0) (e r) :
    M.normal e r (M.D (M.W e G))=0 := by
  rw [normal,M.sdW h d,M.sdW h d];ring
lemma NNW (h : ∀ t, M.shear t G=0) (d : M.D G=0) (e r) :
    M.normal e r (M.normal e r (M.W e G))=0 := by
  have one : M.normal e r (M.shear e (M.W e G))=0 := by
    rw [M.sSelf d (h e),prodD (M.normalDer e r).law,(M.normalDer e r).B0,M.NdW h d];ring
  have two : M.normal e r (M.shear r (M.W e G))=0 := by
    rw [normal,M.ssW (h r),M.commute e r,M.sdSelf h d];ring
  have l := (M.normalDer e r).law
  change M.normal e r (M.factor e r * M.shear r (M.W e G) -
    M.mixed e r * M.shear e (M.W e G))=0
  rw [l.sub,prodD l,prodD l,M.Nfactor,M.Nmixed,one,two];ring

end System
end
end Three
