module

public import Axis.Pack

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset
variable {f a c : ι→E} {ξ : E}

variable [CharZero E] [IsAlgClosed E]
namespace Scene
variable (k : Scene v B s₀ X d w P ξ y f a c)
include k

theorem conflict : Conflict v k.left k.right ξ y P := by
  have n : k.left.set.card + k.right.set.card=s₀.card :=
    card_filter_add_card_filter_not (s:=s₀) (fun i => v (d i)<1)
  refine ⟨k.pole.h,n.le.trans k.pole.size,k.r,k.l,k.small,k.pole.fixed,?_,?_⟩
  · rw [k.val₁,k.val₂,←mul_add,←add_sub_assoc,ordered,outside,
      sum_filter_add_sum_filter_not,k.pole.potential,sub_self,mul_zero]
  rw [k.grad₁,k.grad₂,←mul_add,ordered,outside,
      sum_filter_add_sum_filter_not,k.force,mul_zero]

theorem exclusion : False := by
  rcases k.mode with ⟨y₀,h⟩|h
  · apply k.conflict.radial _ _ y₀
    · intro i hi
      change a i*f i=1
      rw [h i (mem_filter.mp hi).1,←pow_two,(k.active hi).fn]
    exact fun i hi => h i (mem_filter.mp hi).1
  apply k.conflict.skew
  intro i hi
  change a i*f i*(c i/a i)=1
  rw [h i (mem_filter.mp hi).1]
  field_simp [(k.active hi).an]
  simpa only [pow_two] using (k.active hi).fn
end Scene

theorem Pole.impossible (u : Pole v B s₀ X d w P) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := u.coordinates
  exact h.exclusion
end Axis
