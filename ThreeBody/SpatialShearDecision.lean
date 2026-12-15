module

public import ThreeBody.SpatialShearSettles

/-! # Halting encoded at fixed energy, momenta and initial expansion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


namespace Program
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos read)
open LongRange (shocks)
variable {c₀ : Code} {n j : ℕ}

abbrev FlightAt (j : ℕ) (c : Code) (D : Set ℝ) (f : ℝ → Triple3) :=
  MaximalFlight mass lineUp (start j c) D f

lemma exists_flight (j : ℕ) (c : Code) : ∃ D f, FlightAt j c D f :=
  spatial _ _ _ ordinary

lemma vanishes (hj : 1 ≤ j) :
    transverse j (Names.value c₀) = 0 ↔ ¬ (eval c₀ 0).Dom := by
  have hj' : (0:ℝ) < j := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hu : 1 + Names.value c₀^2 ≠ 0 := by positivity
  rw [←Names.zero_iff]
  simp [transverse,hu,hj'.ne']

/-- For each prescribed speed the whole family has a bounded pair and
the same conserved quantities. Even contact in a fixed finite window
and contact arbitrarily late give the same undecidable predicate. -/
theorem physical (hj : 1 ≤ j) (hk : j ≤ 2) (H : FlightAt j c₀ D f) :
    Level j (start j c₀) ∧ Ici 0 ⊆ D ∧ Outcome D f ∧
    ((shocks f).Infinite ↔ ¬ (eval c₀ 0).Dom) ∧
    ((shocks f).Nonempty ↔ ¬ (eval c₀ 0).Dom) ∧
    (∀ T ≥ 0, (∃ t ∈ Ioo T (T+13), lengthAt f t = 0) ↔ ¬ (eval c₀ 0).Dom) ∧
    ((∀ t ≥ 0, Sundman.ordinary (f t)) ↔ (eval c₀ 0).Dom) := by
  have hf := fate H (window hj hk c₀).profile
  have hz := vanishes (c₀:=c₀) hj
  have hn (hs : (eval c₀ 0).Dom) : transverse j (Names.value c₀) ≠ 0 :=
    fun h => hz.mp h hs
  have hu (hs : (eval c₀ 0).Dom) : ∀ t ≥ 0, Sundman.ordinary (f t) :=
    fun t ht => (hf.free (hn hs) t ht).1
  have hi := hf.hits.trans hz
  refine ⟨match_level _ _,hf.complete,hf.escape,hi,⟨?_,fun h => (hi.mpr h).nonempty⟩,
    fun T hT => ⟨?_,fun h => hf.exact (hz.mpr h) T hT⟩,⟨?_,hu⟩⟩
  · rintro ⟨t,ht,h⟩ hs
    exact h (hu hs t ht)
  · rintro ⟨t,ht,h⟩ hs
    have hl := (hf.free (hn hs) t (hT.trans ht.1.le)).2.2.1
    rw [h] at hl
    exact hl.not_ge (by positivity)
  intro h
  by_contra hn'
  obtain ⟨t,ht,ht'⟩ := (hi.mpr hn').nonempty
  exact ht' (h t ht)

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
