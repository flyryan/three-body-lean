module

public import ThreeBody.SpatialTuneZero

/-! # The launch that hits on a given pass and the launch with vanishing limiting spin -/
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

theorem finite (n : ℕ) : Response (fun k => measure n (φ k) k) :=
  ⟨fun {_} hk => H.test n hk,fun {_ _} hk hl => (H.response n hk hl).1⟩

theorem limit : Response (fun k => target (φ k) k) := by
  constructor
  · intro k hk
    obtain ⟨F⟩ := H.pull hk
    exact F.trial.initial_error.trans (by norm_num)
  intro k l hk hl
  exact (distortion (H.fast k) (H.fast l) hk hl (H.shift hk hl)).trans
    (by linarith only [abs_nonneg (k-l)])

def contact (n : ℕ) := (H.finite n).zero.exists.choose
def tuned := H.limit.zero.exists.choose

lemma index (n : ℕ) :
    |H.contact n| ≤ 1/100 ∧ measure n (φ (H.contact n)) (H.contact n) = 0 :=
  (H.finite n).zero.exists.choose_spec

lemma hits (hk : |k| ≤ 1/100) (n : ℕ) :
    measure n (φ k) k = 0 ↔ k = H.contact n :=
  ⟨fun h => (H.finite n).inj hk (H.index n).1 (h.trans (H.index n).2.symm),
    by rintro rfl;exact (H.index n).2⟩

lemma result : |H.tuned| ≤ 1/100 ∧ target (φ H.tuned) H.tuned = 0 :=
  H.limit.zero.exists.choose_spec

lemma aims : selects (φ H.tuned) H.tuned := by
  obtain ⟨F⟩ := H.pull H.result.1
  exact F.trial.selected_iff.mpr (F.trial.zero_iff.mp H.result.2)

theorem only : selects (φ k) k ↔ k = H.tuned :=
  ⟨fun h => H.limit.inj h.small.le H.result.1 (h.target_eq.trans H.result.2.symm),
    by rintro rfl;exact H.aims⟩

lemma tight (n : ℕ) : |H.contact n| ≤ 1/25000 := by
  have he := H.test n (H.index n).1
  rwa [(H.index n).2,zero_sub,abs_neg] at he

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
