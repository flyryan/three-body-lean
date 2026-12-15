module

public import ThreeBody.SpatialTuneSecant

/-! # Fixed speed and fixed energy as two choices of launch curve -/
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

/-- The signed relative angular momentum at pass n. Values outside the
specified launch region play no role. -/
def measure (n : ℕ) (p k : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ p ∧ |k| ≤ 1/100 then (Classical.choice (sweep h.1 h.2)).reading n else k

lemma Sweep.measure_eq (H : Sweep p k) (n : ℕ) :
    measure n p k = H.reading n := by
  rw [measure,dite_eq_left (show 1 ≤ p ∧ |k| ≤ 1/100 from ⟨H.trial.fast,H.trial.small⟩)]
  exact Sweep.identical _ _ n

structure Curve (φ : ℝ → ℝ) : Prop where
  fast : ∀ k, 1 ≤ φ k
  shift : ∀ {k l}, |k| ≤ 1/100 → |l| ≤ 1/100 → |φ k-φ l| ≤ 3*|k-l|

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n : ℕ}

lemma constant (h : 1 ≤ p) : Curve (fun _ => p) :=
  ⟨fun _ => h,by intro k l _ _; rw [sub_self,abs_zero];positivity⟩

lemma level (h : -(2/3) ≤ e) : Curve (Tilt.adjust e) := by
  refine ⟨fun _ => le_max_left _ _,?_⟩
  intro k l hk hl
  exact same_energy_slice (le_max_left _ _) (le_max_left _ _) hk hl
    ((Enclosures.Tune.energy h hk).trans (Enclosures.Tune.energy h hl).symm)

include H

lemma pull (hk : |k| ≤ 1/100) : Nonempty (Sweep (φ k) k) := sweep (H.fast k) hk

lemma test (n : ℕ) (hk : |k| ≤ 1/100) :
    |measure n (φ k) k - k| ≤ 1/25000 := by
  obtain ⟨F⟩ := H.pull hk
  rw [F.measure_eq]
  apply (abs_sub_le _ (target (φ k) k) _).trans
  rw [abs_sub_comm (F.reading n)]
  linarith only [F.close_target n,F.trial.initial_error]

lemma response (n : ℕ) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100) :
    |(measure n (φ k) k - measure n (φ l) l) - (k-l)| ≤ |k-l|/128 ∧
    |(measure n (φ k) k - measure n (φ l) l) -
      (target (φ k) k - target (φ l) l)| ≤ 4*|k-l|/Sweep.widthAt n := by
  obtain ⟨F⟩ := H.pull hk
  obtain ⟨G⟩ := H.pull hl
  rw [F.measure_eq,G.measure_eq]
  exact F.compare G n le_rfl (H.shift hk hl)

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
