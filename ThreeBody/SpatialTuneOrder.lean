module

public import ThreeBody.SpatialTuneCrossing

/-! # The launches producing contact are strictly ordered -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

lemma root (F : Sweep (φ (H.contact n)) (H.contact n)) : F.reading n = 0 := by
  rw [←F.measure_eq]; exact (H.index n).2

lemma negative (n : ℕ) : H.contact n < 0 := by
  obtain ⟨F⟩ := H.pull (H.index n).1
  by_contra! hp
  have hh : 0 < F.reading n :=
    F.trial.single le_rfl (F.date_pos n) (by rw [F.trial.at_launch];exact hp)
  exact hh.ne' (H.root F)

lemma chosen (F : Sweep (φ H.tuned) H.tuned) : Tilt.Chosen (φ H.tuned) H.tuned F.D F.f :=
  ⟨F.trial.run,F.trial.fast,H.aims.small,F.trial.hit_iff.mp H.result.2⟩

lemma above (n : ℕ) : H.tuned < H.contact n := by
  obtain ⟨F⟩ := H.pull H.result.1
  apply (H.finite n).reflect (H.index n).1 H.result.1
  rw [(H.index n).2,F.measure_eq]
  exact (H.chosen F).negative (F.date_pos n).le

/-- A later collision demands a strictly more negative transverse launch. -/
theorem ordered : StrictAnti H.contact := by
  intro m n h
  obtain ⟨F⟩ := H.pull (H.index m).1
  apply (H.finite n).reflect (H.index m).1 (H.index n).1
  rw [(H.index n).2,F.measure_eq]
  exact F.trial.single (F.date_pos m).le (F.dates h) (H.root F).ge

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
