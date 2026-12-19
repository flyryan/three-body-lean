module

public import Axis.Tangent

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset

structure Scene (v : Valuation E Γ) (B : Subfield E)
    (s : Finset ι) (X d w : ι→E) (P ξ y : E) (f a c : ι→E) : Prop where
  pole : Pole v B s X d w P
  r : 0<v ξ
  l : v ξ<1
  small : v y<1
  least : ∀ k∈s, v ξ ≤ v (d k)
  hf : ∀ k∈s, f k∈B
  ha : ∀ k∈s, a k∈B
  hc : ∀ k∈s, c k∈B
  repr : ∀ k∈s, X k=f k+(a k+c k*y)*ξ^2
  force : ∑ k∈s, lineWeight w d c k=0
  mode : (y≠0 ∧ ∀ k∈s, a k=f k) ∨ ∀ k∈s, c k=f k

namespace Pole
variable [IsAlgClosed E] [CharZero E]
variable (u : Pole v B s₀ X d w P)
include u

set_option maxHeartbeats 500000 in
theorem coordinates : ∃ ξ y f a c, Scene v B s₀ X d w P ξ y f a c := by
  obtain ⟨i,hi,j,hj,ij,a,m,least⟩ := u.tied
  have a' := m ▸ a
  obtain ⟨A,C,q⟩ := u.span i hi j hj ij a a'
  obtain ⟨b,hb,x,sx,eq₁,e⟩ := active_sign u.h a (u.dist i hi)
  obtain ⟨g,hg,z,sz,eq₂,e'⟩ := active_sign u.h a' (u.dist j hj)
  have nz := pow_pos (v.pos_iff.mpr (u.apart i hi)) 2
  have wx : x≠z := by
    intro bad
    apply ij
    apply u.inj hi hj
    dsimp only
    rw [eq₁,eq₂,mul_pow,mul_pow,sx,sz,bad]
  rw [←m] at e'
  obtain ⟨t,y,j₀,j₁,k⟩ := directions u.h e nz e' wx
  obtain ⟨ξ,T⟩ := IsAlgClosed.exists_pow_nat_eq t zero_lt_two
  have eq : v ξ=v (d i) :=
    (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn zero_le zero_le
      (by rw [←map_pow,T,k.vr])
  let f := fun l => A l*b + C l*g
  let slope := fun l => A l*b + C l*g*j₁
  let side := fun l => A l*b*j₀ + C l*g
  have l (r : ι) (h : r∈s₀) := B.mul_mem (q.fixed₁ r h) hb
  have n (r : ι) (h : r∈s₀) := B.mul_mem (q.fixed₂ r h) hg
  refine ⟨ξ,y,f,slope,side,u,eq.symm ▸ (v.pos_iff.mpr (u.apart i hi)),
    eq.symm ▸ a,k.tiny,(fun r s => eq.le.trans (least r s)),
    (fun r s => B.add_mem (l r s) (n r s)),
    (fun r s => B.add_mem (l r s) (B.mul_mem (n r s) k.n)),
    (fun r s => B.add_mem (B.mul_mem (l r s) k.m) (n r s)),?_,?_,?_⟩
  · intro r h
    rw [q.repr r h,eq₁,eq₂,k.first,k.second,T]
    unfold slope side f;ring
  · have sum : ∑ r∈s₀, lineWeight w d (fun l => A l*b*j₀+C l*g) r =
        (∑ r∈s₀, lineWeight w d A r)*(b*j₀) + (∑ r∈s₀, lineWeight w d C r)*g := by
      rw [sum_mul,sum_mul,←sum_add_distrib]
      apply sum_congr rfl
      intro r _
      unfold lineWeight;ring
    exact sum.trans (by rw [q.left,q.right,zero_mul,zero_mul,add_zero])
  · rcases k.modes with ⟨_,m₁,d⟩|m₀
    · exact Or.inl ⟨d,fun r _ => by unfold slope f; rw [m₁,mul_one]⟩
    exact Or.inr (fun r _ => by unfold side f;rw [m₀,mul_one])

end Pole
end Axis
