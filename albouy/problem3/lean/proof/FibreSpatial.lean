import FibreFreedom

/-! Zero angular momentum forces the two momenta and both edge
velocities to be in the position plane. No sign of the energy
and no assumption on the instantaneous velocity rank are used. -/
namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E] {A : Axes E}
  {x y p q : V E} {m : Data} {φ : Phase →+* E} {h : ℝ} {F : E → E}

lemma Aligned.normal (s : Aligned A x y) :
    x ×₃ y=((x ×₃ y) ⋆₃ A.n) • A.n := by
  apply sub_eq_zero.mp
  apply perp_zero s.nz
  · rw [dot_sub,dot_mul,dot_comm x A.n,s.nx,dot_comm,cross_dot_l,mul_zero,sub_zero]
  · rw [dot_sub,dot_mul,dot_comm y A.n,s.ny,dot_comm,cross_dot_r,mul_zero,sub_zero]
  · rw [dot_sub,dot_mul,A.nn,mul_one,dot_comm,sub_self]

lemma Aligned.planar (s : Aligned A x y) (u : x ×₃ p + y ×₃ q=0) :
    A.n ⋆₃ p=0 ∧ A.n ⋆₃ q=0 := by
  have a := congrArg (dot3 y) u
  rw [dot_add,dot_comm y (y ×₃ q),cross_dot_l,add_zero,dot_cycle,cross_flip y,
    dot_zero] at a
  have b := congrArg (dot3 x) u
  rw [dot_add,dot_comm x (x ×₃ p),cross_dot_l,zero_add,dot_cycle,dot_zero] at b
  rw [s.normal,mul_dot] at b
  have v : (x ×₃ y) ⋆₃ p=0 := by
    have r : (-(x ×₃ y)) ⋆₃ p= -((x ×₃ y) ⋆₃ p) := by simp [dot3];ring
    rw [r,neg_eq_zero] at a
    exact a
  rw [s.normal,mul_dot] at v
  exact ⟨(mul_eq_zero.mp v).resolve_left s.nz,(mul_eq_zero.mp b).resolve_left s.nz⟩

structure Orbit (m : Data) (h : ℝ) (φ : Phase →+* E) (F : E → E) : Prop where
  law : Law F
  flow : ∀ p, F (φ p)=φ (m.derivative p)
  angle : φ ∘ m.L=0
  energy : φ m.H=scalar φ h

namespace Orbit
variable (o : Orbit m h φ F)
include o

lemma real (r) : F (scalar φ r)=0 := by
  rw [scalar,RingHom.comp_apply,o.flow,m.dsc,map_zero]

lemma position (i) : F (φ (position i))=φ (velocity i) := by
  rw [o.flow];exact congrArg φ (m.Dq i)

lemma first' : F ∘ first φ=speed₁ φ := funext fun i => o.position (.inl i)
lemma second' : F ∘ second φ=speed₂ φ := funext fun i => o.position (.inr i)

lemma angular : first φ ×₃ (φ ∘ m.P₁)+second φ ×₃ (φ ∘ m.P₂)=0 := by
  have b := o.angle
  rw [Data.L,map_addv,map_cross,map_cross] at b
  exact b

lemma speeds (s : Aligned A (first φ) (second φ)) :
    A.n ⋆₃ speed₁ φ=0 ∧ A.n ⋆₃ speed₂ φ=0 := by
  obtain ⟨r,t⟩ := s.planar o.angular
  constructor
  · rw [speed₁,m.ve_one,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,r,t,mul_zero,
      mul_zero,sub_zero]
  · rw [speed₂,m.ve_two,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,r,t,mul_zero,
      mul_zero,sub_zero]

lemma fixed [CharZero E] (s : Aligned A (first φ) (second φ)) : A.Fixed F := by
  apply s.fixed o.law
  · rw [o.first'];exact (o.speeds s).1
  · rw [o.second'];exact (o.speeds s).2

end Orbit
end
end Three.RealPhase.Fibre
