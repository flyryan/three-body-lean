module

public import ThreeBody.SpatialTuneDirection

/-! # Indexing close passes by successive odd multiples of pi -/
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

namespace Sweep
variable (H : Sweep p k)

def phaseMark (n : ℕ) : ℝ := n*(2*π)+π

lemma mark_pos (n : ℕ) : 0 < phaseMark n := by unfold phaseMark; positivity

lemma marks : StrictMono phaseMark := by
  intro a b hab
  apply add_lt_add_left
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

variable {n m : ℕ}

lemma progressing : StrictMonoOn H.angle (Ici 0) := by
  intro a ha b _ hab
  have ht := (H.travel ha hab.le).1
  linarith only [ht,hab]

lemma far : Tendsto H.angle atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop
    (by norm_num : (0:ℝ) < 8/5))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simpa only [id,sub_zero,H.angle_zero] using (H.travel le_rfl hs).1

lemma continuous : ContinuousOn H.angle (Ici 0) := fun _ hs =>
  (H.angle_rate hs).continuousAt.continuousWithinAt

lemma reaches (n : ℕ) : ∃ s ≥ (0:ℝ), H.angle s = phaseMark n :=
  intermediate_value_Ici H.continuous H.far (H.angle_zero.le.trans (mark_pos n).le)

/-- The first close pass has index zero. -/
def tick (n : ℕ) := (H.reaches n).choose
def date (n : ℕ) := H.α (H.tick n)
def reading (n : ℕ) := H.spin (H.tick n)

lemma tick_nonneg (n : ℕ) : 0 ≤ H.tick n := (H.reaches n).choose_spec.1

lemma mark (n : ℕ) : H.angle (H.tick n) = phaseMark n := (H.reaches n).choose_spec.2

lemma tick_pos (n : ℕ) : 0 < H.tick n := by
  apply (H.tick_nonneg n).lt_of_ne
  intro he
  have hh := H.mark n
  rw [←he,H.angle_zero] at hh
  exact (mark_pos n).ne hh

lemma only (hs : 0 ≤ s) (he : H.angle s = phaseMark n) : s = H.tick n :=
  H.progressing.injOn hs (H.tick_nonneg n) (he.trans (H.mark n).symm)

lemma ticks : StrictMono H.tick := by
  intro m n h
  by_contra! hn
  have hh := H.progressing.monotoneOn (H.tick_nonneg n) (H.tick_nonneg m) hn
  rw [H.mark,H.mark] at hh
  exact (marks h).not_ge hh

lemma dates : StrictMono H.date := fun m n h =>
  H.ray.increasing (H.tick_nonneg m) (H.tick_nonneg n) (H.ticks h)

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
