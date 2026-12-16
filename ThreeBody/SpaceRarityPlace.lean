module

public import ThreeBody.SpaceRarityRatio
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Field.ZMod

/-! # A residue field in which to test rational parameters -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing
namespace Place

abbrev Fiber (V : ValuationSubring ℝ) := ResidueField V

/-- A place on the reals lying above any specified prime.
Only its valuation ring and residue map enter the proof. -/
theorem exists_above {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℝ, CharP (Fiber V) p := by
  let A := (Int.castRingHom ℝ).range
  have ht : Ideal.span {(p:A)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro he
    obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp he
    obtain ⟨n,hn⟩ := x.property
    have hu : (p:ℝ)*(n:ℝ) = 1 := by
      have h := congrArg A.subtype hx
      rw [map_mul,map_natCast,map_one] at h
      change (p:ℝ)*(x:ℝ)=1 at h
      change (n:ℝ)=(x:ℝ) at hn
      rwa [hn]
    have hj : (p:ℤ)*n=1 := by exact_mod_cast hu
    have ha := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨n,hj⟩)
    have := hp.two_le
    omega
  obtain ⟨V,_,h⟩ := Ideal.image_subset_nonunits_valuationSubring _ ht
  refine ⟨V,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  have hs : (p:ℝ) ∈ V.nonunits :=
    h ⟨(p:A),Ideal.subset_span (Set.mem_singleton _),map_natCast A.subtype p⟩
  change (p:ℝ) ∈ (V.nonunits : Set ℝ) at hs
  rw [←ValuationSubring.image_maximalIdeal] at hs
  obtain ⟨x,hx,hv⟩ := hs
  have he : x=(p:V) := Subtype.ext (by
    change (x:ℝ) = V.toSubring.subtype (p:V)
    rwa [map_natCast])
  subst x
  rw [←map_natCast (residue V) p]
  exact (residue_eq_zero_iff _).mpr hx

variable {V : ValuationSubring ℝ}

/-- Outside the valuation ring the reciprocal reduces to zero. -/
lemma invert {x : ℝ} (hx : x∉V) :
    ∃ y : V, (y:ℝ)=x⁻¹ ∧ residue V y=0 := by
  have h := V.inv_mem_nonunits_iff.mpr (Or.inr hx)
  change x⁻¹ ∈ (V.nonunits : Set ℝ) at h
  rw [←ValuationSubring.image_maximalIdeal] at h
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,he,(residue_eq_zero_iff _).mpr hy⟩

lemma vanishes {x : V} (h : (x:ℝ)=0) : residue V x=0 := by
  rw [show x=0 from Subtype.ext h,map_zero]

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
