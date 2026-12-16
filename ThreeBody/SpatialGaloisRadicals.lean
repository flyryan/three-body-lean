module

public import ThreeBody.SpatialGaloisSymmetric
public import Mathlib.FieldTheory.AbelRuffini

/-! # An obstruction to formulas using field operations and extraction of roots -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

theorem not_solvable {l : Row} (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l)) :
    ¬Group.IsSolvable (Place.Strip.poly l).Gal := by
  obtain ⟨e⟩ := symmetric hl hd hi
  intro h
  have hs := Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective
  apply Equiv.Perm.not_isSolvable (Fin 401) _ hs
  rw [Cardinal.mk_fintype,Fintype.card_fin]
  norm_num

variable {E : Type} [Field E] [Algebra ℚ E]

/-- This also rules out expressions using intermediate roots in a larger
ambient field whenever the final answer solves the same polynomial there. -/
theorem no_radicals {l : Row} (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l))
    {x : E} (hx : Place.Strip.evaluate x l=0) : x ∉ solvableByRad ℚ E := by
  intro h
  exact not_solvable hl hd hi (isSolvable_gal_of_irreducible h hi
    ((eval_rat x l).trans hx))

theorem reciprocal {l : Row} (hl : l.map (fun z => z%71)=full)
    (hd : (Place.Strip.poly l).natDegree=401) (hi : Irreducible (Place.Strip.poly l))
    {x : E} (hx : Place.Strip.evaluate (11/x) l=0) : x ∉ solvableByRad ℚ E := by
  intro h
  have h₁ : (11:E) ∈ solvableByRad ℚ E := by
    simp
  exact no_radicals hl hd hi hx (div_mem h₁ h)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
