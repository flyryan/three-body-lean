module

public import ThreeBody.SpatialGaloisRadicals
public import ThreeBody.SpaceRarityJoin401

/-! # The Galois group and radical obstruction for the concrete polynomial -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

/-- The concrete polynomial of degree 401 has full symmetric Galois group. -/
theorem group_401 : Nonempty ((Place.Strip.poly Critical.P).Gal ≃* Equiv.Perm (Fin 401)) :=
  symmetric Critical.mod71 Critical.degree Critical.irreducible

theorem nonsolvable_401 : ¬ Group.IsSolvable (Place.Strip.poly Critical.P).Gal :=
  not_solvable Critical.mod71 Critical.degree Critical.irreducible

variable {E : Type} [Field E] [Algebra ℚ E]

theorem root_401 {x : E} (hx : Place.Strip.evaluate x Critical.P=0) :
    x ∉ solvableByRad ℚ E :=
  no_radicals Critical.mod71 Critical.degree Critical.irreducible hx

theorem scale_401 {x : E} (hx : Place.Strip.evaluate (11/x) Critical.P=0) :
    x ∉ solvableByRad ℚ E :=
  reciprocal Critical.mod71 Critical.degree Critical.irreducible hx

theorem isolated_example : ∃ r : ℝ,
    Place.Strip.Contains Critical.lower Critical.upper Critical.denom r ∧
    Place.Strip.evaluate r Critical.P=0 ∧ (minpoly ℚ r).natDegree=401 ∧
    r ∉ solvableByRad ℚ ℝ := by
  obtain ⟨r,hh,hr⟩ := Critical.root
  exact ⟨r,hh,hr,(Critical.root_degree hr).2,root_401 hr⟩

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
