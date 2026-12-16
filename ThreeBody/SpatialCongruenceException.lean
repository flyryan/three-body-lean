module

public import ThreeBody.SpatialCongruenceMirror
public import ThreeBody.SpatialCongruencePlanar

/-! # The exact exceptional set for identification from the three distance graphs -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


/-- The unmeasured orientation is the only exception to identification. -/
theorem resolution (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Together P V Q W D F f g ∨
      ((∀ t ∈ D, Equilateral (f t)) ∧ Equivalent P (flipped P V) Q W) := by
  rw [five H K ho hp,←inputs H K ho hp,together_iff H K ho hp,←uniform_iff H ho]
  constructor
  · rintro ⟨hr,hd|hu⟩
    · exact Or.inl (criterion.mpr ⟨hr,hd⟩)
    exact (alternatives ho hp hu hr).imp_right (And.intro hu)
  rintro (h|⟨hu,h⟩)
  · obtain ⟨hr,hd⟩ := criterion.mp h
    exact ⟨hr,Or.inl hd⟩
  exact ⟨(rows_flipped ho hu).symm.trans (criterion.mp h).1,Or.inr hu⟩

/-- This is an actual second solution whenever the skew is nonzero, for
every mass list, with exactly the original maximal time interval. -/
theorem partner (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (hu : Uniform P V) (hs : skew P V ≠ 0) :
    ∃ g, MaximalFlight M P (flipped P V) D g ∧ History D D f g ∧
      ¬Together P V P (flipped P V) D D f g := by
  obtain ⟨F,g,K⟩ := spatial M P (flipped P V) ho
  have hh := (inputs H K ho ho).mp ⟨(rows_flipped ho hu).symm,Or.inr hu⟩
  obtain rfl := hh.1
  refine ⟨g,K,hh,?_⟩
  intro h
  have he := (criterion.mp ((together_iff H K ho ho).mp h)).2
  rw [skew_flipped] at he
  exact hs (by linarith)

/-- Necessary and sufficient condition on the input, free of trajectories. -/
theorem ambiguous_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    (∃ Q W F g, MaximalFlight M Q W F g ∧ Sundman.ordinary Q ∧
      History D F f g ∧ ¬Together P V Q W D F f g) ↔ Uniform P V ∧ skew P V ≠ 0 := by
  constructor
  · rintro ⟨Q,W,F,g,K,hp,hh,ht⟩
    obtain ⟨hr,hk⟩ := (inputs H K ho hp).mpr hh
    have he : ¬Equivalent P V Q W := mt (together_iff H K ho hp).mpr ht
    have hn := fun h => he (criterion.mpr ⟨hr,h⟩)
    have hu := hk.resolve_left hn
    have hd := ((criterion.mp ((alternatives ho hp hu hr).resolve_left he))).2
    rw [skew_flipped] at hd
    exact ⟨hu,fun hz => hn (by linarith)⟩
  rintro ⟨hu,hs⟩
  obtain ⟨g,K,hh,ht⟩ := partner H ho hu hs
  exact ⟨P,flipped P V,D,g,K,ho,hh,ht⟩

end ThreeBody.Space.Congruence
