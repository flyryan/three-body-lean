import FibreRates

/-! The mass change preserves the position–momentum pairing.
Its skew part is precisely the angular momentum and its diagonal
value gives twice the kinetic energy. -/
namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {F : E → E}

lemma Axes.pairing {x y p q : V E} (j k : E) (u : V E) (v : V E)
    (a : u=g.a • p+g.c • q) (b : v=g.b • q) :
    A.comp j (g.L x)*A.comp k u+A.comp j (g.R x y)*A.comp k v=
      A.comp j x*A.comp k p+A.comp j y*A.comp k q := by
  have t := congrArg (A.comp j) (g.left x)
  have s := congrArg (A.comp j) (g.right x y)
  rw [A.comp_scale] at t
  rw [A.comp_add,A.comp_scale,A.comp_scale] at s
  rw [a,b,A.comp_add,A.comp_scale,A.comp_scale,A.comp_scale]
  linear_combination A.comp k p*t+A.comp k q*s

lemma Axes.planar_pair {x y p q : V E} (u : A.n ⋆₃ x=0) (v : A.n ⋆₃ y=0)
    (a : x ×₃ p+y ×₃ q=0) :
    A.plus x*A.minus p+A.plus y*A.minus q=x ⋆₃ p+y ⋆₃ q := by
  have k := congrArg (dot3 A.n) a
  rw [dot_add,dot_zero] at k
  rw [A.product u,A.product v]
  linear_combination -A.j*k

lemma Axes.opposite_pair {x y p q : V E} (u : A.n ⋆₃ p=0) (v : A.n ⋆₃ q=0)
    (a : x ×₃ p+y ×₃ q=0) :
    A.minus x*A.plus p+A.minus y*A.plus q=x ⋆₃ p+y ⋆₃ q := by
  have r : p ×₃ x+q ×₃ y=0 := by
    rw [cross_flip p,cross_flip q,←neg_add,a,neg_zero]
  rw [mul_comm,mul_comm (A.minus y),Axes.planar_pair u v r,dot_comm p,dot_comm q]

namespace Readout
variable (r : Readout m h φ F A g)
include r

omit r in
lemma skew (m : Data) (φ : Phase →+* E) : speed₁ φ ×₃ (φ ∘ m.P₁)+speed₂ φ ×₃ (φ ∘ m.P₂)=0 := by
  rw [speed₁,speed₂,m.ve_one,m.ve_two,map_subv,map_subv,smap,smap,smap,smap]
  have t (a b c : V E) : (a-b) ×₃ c=a ×₃ c-b ×₃ c := by
    funext i;fin_cases i <;> simp [cross] <;> ring
  rw [t,t,scaled_cross,scaled_cross,scaled_cross,scaled_cross,cross_self,cross_self,
    smul_zero,smul_zero,cross_flip (φ ∘ m.P₂),smul_neg,zero_sub,neg_neg,zero_sub,add_neg_cancel]

variable [CharZero E]
lemma angle_eq :
    (g.site A m h φ).x*F (g.site A m h φ).y+(g.site A m h φ).r*F (g.site A m h φ).d=
    (g.site A m h φ).y*F (g.site A m h φ).x+(g.site A m h φ).d*F (g.site A m h φ).r := by
  rw [r.dx,r.dy,r.dr,r.dd]
  have p := r.toAligned.planar r.angular
  simp only [Mix.site,Axes.plus,Axes.minus]
  rw [Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2,
    Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2]
  exact (Axes.planar_pair r.nx r.ny r.angular).trans
    (Axes.opposite_pair p.1 p.2 r.angular).symm

lemma speed_eq :
    F (g.site A m h φ).x*F (g.site A m h φ).y+F (g.site A m h φ).r*F (g.site A m h φ).d=
      speed₁ φ ⋆₃ (φ ∘ m.P₁)+speed₂ φ ⋆₃ (φ ∘ m.P₂) := by
  rw [r.dx,r.dy,r.dr,r.dd]
  have p := r.speeds r.toAligned
  unfold Axes.plus Axes.minus
  rw [Axes.pairing _ _ _ _ r.momentum.1 r.momentum.2]
  exact Axes.planar_pair p.1 p.2 (skew m φ)
end Readout
end
end Three.RealPhase.Fibre
