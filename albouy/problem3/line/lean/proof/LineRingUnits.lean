import LineTameFinal
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A discrete valuation ring embedded in its fraction field gives the elementary local data. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero E] {i : K →+* E} {x y z : E} {S : Subring E}


omit [CharZero E] in
theorem unit_iff {a : S} (g : a≠0) : IsUnit a ↔ (a:E)⁻¹∈S := by
  have n : (a:E)≠0 := fun h => g (Subtype.ext h)
  constructor
  · intro u
    obtain ⟨b,t⟩ := isUnit_iff_exists_inv.mp u
    have d : (a:E)*(b:E) = 1 := congrArg Subtype.val t
    rw [←eq_inv_of_mul_eq_one_right d]
    exact b.property
  intro h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,h⟩,Subtype.ext (mul_inv_cancel₀ n)⟩

omit [CharZero E] in
theorem dichotomy [IsDiscreteValuationRing S] {u : S} (p : Irreducible u) (h : x∈S) :
    x⁻¹∈S ∨ Multiple S u x := by
  by_cases e : x=0
  · exact Or.inl (by rw [e,inv_zero];exact S.zero_mem)
  let a : S := ⟨x,h⟩
  have n : a≠0 := fun g => e (congrArg Subtype.val g)
  by_cases j : IsUnit a
  · exact Or.inl ((unit_iff n).mp j)
  right
  have g : a ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal a).mpr j
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp p,Ideal.mem_span_singleton] at g
  exact multiple_iff.mpr g

omit [CharZero E] in
theorem clear [IsDiscreteValuationRing S] {u : S} (p : Irreducible u)
    (d : ∀ x : E, ∃ a b : S, b≠0 ∧ x*(b:E)=(a:E)) (x : E) :
    LogPole.Clears S u x := by
  obtain ⟨a,b,n,k⟩ := d x
  obtain ⟨m,v,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible n p
  have t := (unit_iff v.ne_zero).mp v.isUnit
  have w : ((v:S):E) ≠ 0 := fun e => v.ne_zero (Subtype.ext e)
  rw [Subring.coe_mul,Subring.coe_pow] at k
  refine ⟨m,?_⟩
  have f := S.mul_mem a.property t
  rw [←k,←mul_assoc,mul_right_comm x,mul_assoc,mul_inv_cancel₀ w,mul_one,mul_comm] at f
  exact f

end
end Three.LineRing
