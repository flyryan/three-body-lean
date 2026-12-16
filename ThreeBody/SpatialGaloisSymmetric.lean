module

public import ThreeBody.SpatialGaloisLiftSwap
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # A full symmetric Galois group on 401 roots -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open NumberField

theorem all_permutations {l : Row} (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l))
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [hs : Fact (((Place.Strip.poly l).map (algebraMap ℚ K)).Splits)] :
    Function.Bijective (Gal.galActionHom (Place.Strip.poly l) K) := by
  classical
  let p := Place.Strip.poly l
  let φ := Gal.galActionHom p K
  have hf : Function.Injective φ := Gal.galActionHom_injective p K
  have hp : p.natDegree.Prime := by rw [show p.natDegree=401 from hd];decide +kernel
  have hr : Fintype.card (p.rootSet K)=p.natDegree :=
    card_rootSet_eq_natDegree hi.separable hs.out
  have hdiv : Fintype.card (p.rootSet K) ∣ Nat.card φ.range := by
    rw [hr,←Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    exact Gal.prime_degree_dvd_card hi hp
  obtain ⟨σ,hσ⟩ := obtain_swap (K:=K) hl hd hi
  refine ⟨hf,MonoidHom.range_eq_top.mp ?_⟩
  refine Equiv.Perm.subgroup_eq_top_of_swap_mem (by rw [hr];exact hp)
    ?_ (show φ σ ∈ φ.range from ⟨σ,rfl⟩) hσ
  simpa only [← Nat.card_eq_fintype_card] using hdiv

/-- As an abstract group it is the full symmetric group on 401 letters. -/
theorem symmetric {l : Row} (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l)) :
    Nonempty ((Place.Strip.poly l).Gal ≃* Equiv.Perm (Fin 401)) := by
  let p := Place.Strip.poly l
  let K := p.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field hi.separable
  let : Fact ((p.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits p⟩
  have hc : Fintype.card (p.rootSet K)=401 :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits p)).trans hd
  let e := Fintype.equivFinOfCardEq hc
  let m := MulEquiv.ofBijective _ (all_permutations hl hd hi K)
  exact ⟨m.trans (Equiv.permCongrHom e)⟩

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
