module

public import Tilt.Tame
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section
noncomputable section
namespace Tilt.Place
open IsLocalRing IsDiscreteValuationRing

variable {F : Type} [Field F]

theorem of_dvr (O : Subring F) [IsDiscreteValuationRing O] [IsFractionRing O F]
    [CharZero (ResidueField O)] :
    ∃ P : Place F, P.O = O ∧ ∀ x : O, P.At (x : F) 0 0 ↔ ¬ IsUnit x := by
  obtain ⟨p,hp⟩ := exists_irreducible (R:=O)
  let P : Place F :=
    { O := O
      k := ResidueField O
      red := residue O
      pi := p
      p := p
      coe_p := rfl
      nz := fun e => hp.ne_zero (Subtype.ext e)
      p_zero := (residue_eq_zero_iff _).mpr (hp.maximalIdeal_eq.symm ▸
          Ideal.subset_span (Set.mem_singleton _))
      factor := fun x hx => by
        rw [residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
        exact hx
      recip := fun x hx => isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp hx)
      split := fun x hx => by
        obtain ⟨n,u,hu⟩ := exists_units_eq_smul_zpow_of_irreducible hp hx
        refine ⟨n,u,?_, (residue_ne_zero_iff_isUnit _).mpr u.isUnit⟩
        rw [hu, Units.smul_def, Algebra.smul_def, mul_comm]
        rfl }
  refine ⟨P, rfl, fun x => ?_⟩
  have g : P.At (x : F) 0 0 ↔ residue O x = 0 :=
    ⟨(P.basic x).unique, fun he => (P.basic x).change he⟩
  rw [g, ← residue_ne_zero_iff_isUnit, not_not]

variable {B : Type} [Field B] (P : Place F) (c : B →+* F) (hc : ∀ z, c z ∈ P.O)

def specialize (hc : ∀ z, c z ∈ P.O) : B →+* P.k :=
  P.red.comp (c.codRestrict P.O hc)

theorem specialized (hc : ∀ z, c z ∈ P.O) (z : B) :
    P.At (c z) 0 (P.specialize c hc z) :=
  P.coeff (hc z)

theorem At.vanish {P : Place F} {x : F} (h : P.At x 0 0)
    (hx : x ≠ 0) : x⁻¹ ∉ P.O := by
  intro e
  have f := h.smul (P.coeff e)
  rw [mul_inv_cancel₀ hx, zero_mul] at f
  exact zero_ne_one (f.unique P.one)

theorem At.unit {P : Place F} {x : F} {a : P.k} (h : P.At x 0 a)
    (hx : x ≠ 0) (he : x⁻¹ ∈ P.O) : a ≠ 0 :=
  fun hz => (h.change hz).vanish hx he

end Tilt.Place
