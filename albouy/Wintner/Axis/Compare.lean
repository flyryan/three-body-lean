module

public import Axis.RegularOrder

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


def activeCut (v : Valuation E Γ) (A : Cluster ι B) (ξ y : E) :=
  A.F v (ξ^2) y - y*A.G v (ξ^2) y
def otherCut (v : Valuation E Γ) (R : Rest ι B) (ξ P : E) :=
  ξ * (P-R.F v (ξ^2) 0)

namespace Conflict
variable (u : Conflict v A R ξ y P)
include u

theorem identity :
    activeCut v A ξ y = ξ * (P-(R.F v (ξ^2) y-(ξ^2)*y*R.G v (ξ^2) y)) := by
  unfold activeCut
  linear_combination u.potential - y*u.gradient

variable [CharZero E] [IsAlgClosed E]
theorem discrepancy :
    v (activeCut v A ξ y-otherCut v R ξ P) ≤ v ξ^5 * v y^2 := by
  rw [u.identity,otherCut,←mul_sub,sub_sub_sub_cancel_left,map_mul,v.map_sub_swap]
  have e := bmul (le_rfl : v ξ≤_) (R.chord u.h u.tiny u.s.le)
  rw [map_pow,mul_pow,←pow_mul,←mul_assoc,←pow_succ'] at e
  rw [map_mul] at e
  exact e

theorem gap : v (A.G v (ξ^2) y) = v ξ ^ 3 ∨
    R.der₀=0 ∧ v (A.G v (ξ^2) y) ≤ v ξ ^ 5 := by
  by_cases s : R.der₀=0
  · exact Or.inr ⟨s,u.G_smaller s⟩
  left
  have d := same ((R.G_error u.h u.tiny u.s.le).trans_lt u.tiny) (u.h.fixed R.der_fixed s)
  rw [u.G_eq,d,mul_one]

theorem possibilities (b : R.Radial) (n : R.set.card≤3) :
    v (otherCut v R ξ P) = v ξ ∨
    v (otherCut v R ξ P) = v ξ^3 ∨
    v (otherCut v R ξ P) = v ξ^5 ∨
    (3≤R.set.card ∧ v (otherCut v R ξ P) = v ξ^7) ∨
    (P=0 ∧ R.m 0=0 ∧ R.m 1=0 ∧ v (otherCut v R ξ P)=0) := by
  rw [otherCut,map_mul,v.map_sub_swap]
  have e := R.layers b n u.h u.fixed u.tiny (by rw [map_pow];exact pow_pos u.pos _)
  rw [map_pow] at e
  cases e with
  | nonzero d => left; rw [d,mul_one]
  | one d => right;left;rw [d,←pow_succ']
  | two d => right;right;left;rw [d,←pow_mul,←pow_succ']
  | three a d => right;right;right;left;exact ⟨a,by rw [d,←pow_mul,←pow_succ']⟩
  | none _ p m n d => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p,m,n,by rw [d,mul_zero]⟩)))

end Conflict
end Axis
