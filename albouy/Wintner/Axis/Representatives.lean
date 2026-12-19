module

public import Axis.Extend

/-! Every bounded element has a constant representative modulo the
maximal ideal. This avoids choosing a Puiseux parameter. -/
@[expose] public section
noncomputable section
namespace Axis
open Polynomial
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {U : ValuationSubring E} {B : Subfield E}

structure Zone (v : Valuation E Γ) (B : Subfield E) : Prop where
  fixed : ∀ {x : E}, x ∈ B → x ≠ 0 → v x = 1
  hit : ∀ {x : E}, v x ≤ 1 → ∃ y ∈ B, v (x-y) < 1

namespace Coeff
variable (h : Coeff U B)
include h

theorem fixed {x : E} (hx : x ∈ B) (hn : x ≠ 0) : U.valuation x = 1 := by
  have a := (U.valuation_le_one_iff _).mpr (h.in_ring hx)
  have b := (U.valuation_le_one_iff _).mpr (h.in_ring (B.inv_mem hx))
  have c : U.valuation x*U.valuation x⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  exact a.antisymm (by simpa only [c,mul_one] using mul_le_mul_right b (U.valuation x))

theorem exact_unless_lifted [IsAlgClosed E] {x : E} (hx : U.valuation x ≤ 1)
    (f : ∀ y ∈ B, ¬U.valuation (x-y) < 1) (p : B[X]) (n : p ≠ 0) :
    U.valuation (aeval x p) = 1 := by
  have : IsAlgClosed B := h.closed
  have e (z : B) : U.valuation (x-z) = 1 :=
    (U.valuation.map_sub_le hx ((U.valuation_le_one_iff _).mpr
      (h.in_ring z.property))).antisymm (le_of_not_gt (f _ z.property))
  have c : U.valuation (aeval x (C p.leadingCoeff)) = 1 := by
    rw [aeval_C]
    exact h.fixed p.leadingCoeff.property ((map_ne_zero_iff _ (algebraMap B E).injective).mpr
      (leadingCoeff_ne_zero.mpr n))
  rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul,map_mul,c,one_mul]
  generalize p.roots = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,ih,mul_one,
      map_sub,aeval_X,aeval_C]
    exact e a

theorem zone [IsAlgClosed E] : Zone U.valuation B := by
  refine ⟨h.fixed,fun {x} hx => ?_⟩
  by_contra f
  push Not at f
  have k := h.exact_unless_lifted hx (fun y hy => not_lt.mpr (f y hy))
  let A := IntermediateField.adjoin B ({x} : Set E)
  have b : B ≤ A.toSubfield := fun y hy => A.algebraMap_mem ⟨y,hy⟩
  have d : A.toSubfield.toSubring ≤ U.toSubring := by
    intro y hy
    obtain ⟨r,s,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff B
      (α:=x) y).mp hy
    apply (U.valuation_le_one_iff _).mp
    by_cases hr : r=0
    · simp [hr]
    by_cases hs : s=0
    · simp [hs]
    rw [map_div₀,k r hr,k s hs,div_one]
  have z : x ∈ B := (h.2 d b) (IntermediateField.subset_adjoin B {x} (Set.mem_singleton _))
  exact not_le.mpr (by simp : U.valuation (x-x) < 1) (f _ z)

end Coeff
end Axis
