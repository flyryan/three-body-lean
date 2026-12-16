module

public import ThreeBody.SpatialGaloisUnique
public import Mathlib.Basic.Complex.Basic

/-! # The degree survives the reciprocal change of variable, even allowing complex radicals -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open IntermediateField

variable {x : ℝ}

lemma pair_field (x : ℝ) : ℚ⟮11/x⟯ = ℚ⟮x⟯ := by
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact div_mem (by simp) (mem_adjoin_simple_self _ _)
  apply adjoin_simple_le_iff.mpr
  have h : 11/(11/x) ∈ ℚ⟮11/x⟯ := div_mem (by simp) (mem_adjoin_simple_self _ _)
  rwa [div_div_cancel₀ (by norm_num : (11:ℝ)≠0)] at h

theorem degree_of_scale (h : Place.Strip.evaluate (11/x) Critical.P=0) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree=401 := by
  obtain ⟨ha,hd⟩ := Critical.root_degree h
  have hc : IsAlgebraic ℚ (11:ℝ) := by simpa using isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 11
  have hb : IsAlgebraic ℚ (11/(11/x)) := by rw [div_eq_mul_inv];exact hc.mul ha.inv
  rw [div_div_cancel₀ (by norm_num : (11:ℝ)≠0)] at hb
  rw [←adjoin.finrank ha.isIntegral,pair_field,adjoin.finrank hb.isIntegral] at hd
  exact ⟨hb,hd⟩

theorem complex_obstruction (h : Place.Strip.evaluate (11/x) Critical.P=0) :
    (x:ℂ) ∉ solvableByRad ℚ ℂ := by
  have hv := Place.Strip.map_evaluate Complex.ofRealHom (11/x) Critical.P
  rw [h,map_zero,Complex.ofRealHom_eq_coe,Complex.ofReal_div,Complex.ofReal_ofNat] at hv
  exact scale_401 hv.symm

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
