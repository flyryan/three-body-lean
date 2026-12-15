module

public import ThreeBody.SpaceFlyoutRadialBranch
public import ThreeBody.SpaceFlyoutEverySpeed

/-! # Executable recognition of a periodic relative-position asymptote -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
open Enclosures
variable {p : Problem} {m : ℕ}

/-- The finite test is complete for nonzero linear escape of A with a
periodic limit in the position of C relative to B. This is a semidecision. -/
theorem periodic_search (p : Problem) :
    (∃ n, Enclosures.Partition.step p n = true) ↔
      ∃ hp : p.Valid, ∃ D f, p.Flight hp D f ∧
        Linear (p.system hp).physical D f ∧ ∃! X, Repeats f X := by
  rw [Enclosures.Partition.bounded_search]
  constructor
  · rintro ⟨hp,D,f,H,h⟩
    exact ⟨hp,D,f,H,(periodic_iff H).mp h⟩
  rintro ⟨hp,D,f,H,h⟩
  exact ⟨hp,D,f,H,(periodic_iff H).mpr h⟩

/-- For a given valid flight, a comparison orbit hits zero if and only if
the positive-floor search never succeeds. Absence of a positive-floor
certificate at a finite stage is insufficient. -/
theorem comparison_collides (hp : p.Valid) (H : p.Flight hp D f)
    (hs : Enclosures.Partition.search p m = true) {X : ℝ → E} (hx : Repeats f X) :
    (∃ t, X t = 0) ↔ ∀ n, Detect.step p n = false := by
  have h := (Enclosures.Partition.search_sound hs).choose_spec D f H
  have hh := (nonsingular_iff H h hx).symm.trans (Detect.detects hp H)
  simpa using not_congr hh

theorem periodic_result (hp : p.Valid) (H : p.Flight hp D f)
    (hs : Enclosures.Partition.search p m = true) :
    Linear (p.system hp).physical D f ∧ ∃! X, Repeats f X :=
  (periodic_iff H).mp ((Enclosures.Partition.search_sound hs).choose_spec D f H)

/-- No assumption that the exact orbit reaches zero is needed. The
approximating two-body orbit does. -/
theorem radial_branch (hp : p.Valid) (H : p.Flight hp D f) :
    ((∃ n, Enclosures.Partition.step p n = true) ∧ ∀ n, Detect.step p n = false) ↔
      Linear (p.system hp).physical D f ∧
        ∃ X, Repeats f X ∧ ∃ t, X t = 0 := by
  rw [← Enclosures.Partition.detects hp H]
  have hh := Detect.detects hp H
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hl,X,hx,_⟩ := (periodic_iff H).mp h
    refine ⟨hl,X,hx,?_⟩
    by_contra! hb
    obtain ⟨n,hi⟩ := hh.mp ((nonsingular_iff H h hx).mpr hb)
    simp [hn] at hi
  rintro ⟨hl,X,hx,t,ht⟩
  have h := hx.outcome hl
  refine ⟨h,fun n => ?_⟩
  by_contra! hn
  exact (nonsingular_iff H h hx).mp
    (hh.mpr ⟨n,Bool.eq_true_of_not_eq_false hn⟩) t ht

/-- Concrete examples at all energy signs. -/
theorem recurring (q : ℚ) (hq : 2/3 ≤ q) :
    ∃ D f X, MaximalFlight BoundedPair.ThreeSpeeds.system BoundedPair.ThreeSpeeds.points
      (BoundedPair.ThreeSpeeds.speeds q) D f ∧ Repeats f X ∧
      (∃ t, X t = 0) ∧ ∀ s ≥ 0, ∃ t ∈ Ioo s (s+15/4), pair (f t) = 0 := by
  obtain ⟨D,f,A,_,_,ha⟩ := BoundedPair.ThreeSpeeds.family
    (k:=(q:ℝ)) (by simpa using (Rat.cast_le (K:=ℝ)).mpr hq)
  have hi := BoundedPair.ThreeSpeeds.all_inputs q hq
  have h := (BoundedPair.ThreeSpeeds.physical_iff q (BoundedPair.ThreeSpeeds.valid q)).mpr A
  obtain ⟨_,X,hx,hz⟩ := (radial_branch _ h).mp ⟨hi.1,hi.2.1⟩
  refine ⟨D,f,X,A,hx,hz,fun s hs => ?_⟩
  obtain ⟨t,ht,he,_⟩ := ha s hs
  exact ⟨t,ht,sub_eq_zero.mpr he.symm⟩

end RadialPhase
end Tidal

end ThreeBody.Space
