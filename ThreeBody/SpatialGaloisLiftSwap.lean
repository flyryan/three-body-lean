module

public import ThreeBody.SpatialGaloisAction
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # The Galois group contains a single transposition -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open NumberField

variable {l : Row} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem obtain_swap (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l))
    [hs : Fact (((Place.Strip.poly l).map (algebraMap ℚ K)).Splits)]
    [DecidableEq ((Place.Strip.poly l).rootSet K)] :
    ∃ σ : (Place.Strip.poly l).Gal, (Gal.galActionHom (Place.Strip.poly l) K σ).IsSwap := by
  classical
  apply with_frobenius K
  intro F _ _ ρ σ hσ
  let p := Place.Strip.poly l
  let a : p.rootSet K → K := fun i => i
  have ha (i : p.rootSet K) : Place.Strip.evaluate (a i) l=0 := by
    rw [←eval_rat]
    exact (Polynomial.mem_rootSet.mp i.property).2
  choose u hu using fun i => reduce_root ρ hl hd (ha i)
  have hin : Function.Injective a := Subtype.val_injective
  have hn := distinct_roots hl ha hu hin
  have hx := reduced_root hl ha hu
  let π := Gal.galActionHom p K (Gal.restrict p K σ)
  have ht : ∀ i, a (π i)=σ (a i) := Gal.galActionHom_restrict p K σ
  have hc : Fintype.card (p.rootSet K)=401 := (card_rootSet_eq_natDegree hi.separable hs.out).trans hd
  refine ⟨(Gal.restrict p K σ)^393,?_⟩
  rw [map_pow]
  exact transposition u hn hx hc (π^393) (track_power a u π hu hσ ht 393)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
