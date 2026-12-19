module

public import Axis.Obstruction

/-! Extend an infinitesimal for a nonconstant length to the algebraic closure. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}


theorem small_at (D : Derivation ℤ F F) {d : F} (f : D d≠0)
    (E : Type) [Field E] (φ : F →+* E) :
    ∃ (U : ValuationSubring E) (B : Subfield E), Coeff U B ∧
      (∀ x∈still D, φ x∈B) ∧ U.valuation (φ d)<1 := by
  have p : D d⁻¹≠0 := by
    rw [D.leibniz_inv,smul_eq_mul,neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (fun g =>
      f (by rw [g,map_zero])))) f)
  obtain ⟨A,sub,missing⟩ := unbounded D p
  have z := A.mem_nonunits_iff.mp (A.mem_nonunits_iff_or.mpr (Or.inr missing))
  let a : A := ⟨d,(A.valuation_le_one_iff _).mp z.le⟩
  have n : ¬IsUnit a := (A.valuation_lt_one_iff a).mpr z
  let g : A →+* E := φ.comp A.toSubring.subtype
  obtain ⟨U,s,h⟩ := IsLocalRing.exists_factor_valuationRing g
  let ψ := g.codRestrict U.toSubring s
  have incl : ((still D).map φ).toSubring ≤ U.toSubring := by
    intro y hy
    obtain ⟨x,b,rfl⟩ := Subfield.mem_map.mp hy
    exact s ⟨x,sub b⟩
  obtain ⟨B,i,k⟩ := enlarge incl
  refine ⟨U,B,k,(fun x hx => i (Subfield.mem_map.mpr ⟨x,hx,rfl⟩)),?_⟩
  apply (U.valuation_lt_one_iff (ψ a)).mp
  intro c
  exact n (IsUnit.of_map ψ a c)
end Axis
