module

public import ThreeBody.SpatialRibbonSequence

/-! # Accuracy from finite data and a complete list of physical tests -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
open Sec.Refine
namespace Calibrate

variable {a b ρ : ℝ} {u v : Index → ℝ} {p : ℚ} {f g : Index → ℚ}
  {s : Finset Index} {mode : Mode} {k N : ℕ}

/-- Compute the data-dependent estimate, validating all corrections in order. -/
def reconstruct (mode : Mode) (f : Index → ℚ) (qs : List Sample) : Option ℚ :=
  sequence mode f 60 (mode.result 72 f) qs

theorem reconstruct_ok {qs : List Sample} {z : ℚ} (ok : certified ws = true)
    (ha : |a| ≤ 2) (hu : Actual a u) (hm : mode.supports s) (hρ : 0 ≤ ρ)
    (hr : ∀ i ∈ s, |(f i:ℝ)-u i| ≤ ρ) (hs : reconstruct mode f qs = some z) :
    |(z:ℝ)-a| ≤ 1/2^(60+21*qs.length) + 75012032*ρ :=
  sequence_ok ok ha hu hm hρ hr (begin_ok ok ha hu hm hρ hr) hs

/-- A separate rational experiment may itself provide the observations.
Corruptions can be arbitrary anywhere outside the reliable set. -/
theorem whole_test {q : Sample} {qs : List Sample} {z : ℚ} (ok : certified ws = true)
    (hp : |(p:ℝ)| ≤ 2) (hq : q.accept p k = true)
    (hm : mode.supports s) (hf : ∀ i ∈ s, f i = q.read i)
    (hs : reconstruct mode f qs = some z) :
    ∃ u, Actual p u ∧ (∀ i ∈ s, |(f i:ℝ)-u i| ≤ bit k) ∧
      |(z:ℝ)-(p:ℝ)| ≤ 1/2^(60+21*qs.length) + 75012032/2^k := by
  obtain ⟨u,hu,_⟩ := actual_values ok hp
  have hr (i : Index) (hi : i ∈ s) : |(f i:ℝ)-u i| ≤ bit k := by
    rw [hf i hi]
    exact q.close ok hp hu hq i
  refine ⟨u,hu,hr,?_⟩
  have hx := reconstruct_ok ok hp hu hm (bit_pos k).le hr hs
  simpa only [bit,mul_one_div] using hx

/-- Independently of the errors' signs, two candidate launches farther
than four error radii apart have disjoint returned intervals. -/
theorem split_intervals {r₀ : ℝ} (h : |(p:ℝ) - a| ≤ r₀)
    (h' : |(r:ℝ) - b| ≤ r₀) (hg : 4*r₀ < b-a) :
    (p:ℝ)+r₀ < (r:ℝ)-r₀ := by
  linarith only [(abs_le.mp h).2,(abs_le.mp h').1,hg]

/-- The two correction rounds in the example suffice even under the
worst errors allowed by the theorem. -/
theorem benchmark {p₁ p₂ : ℚ}
    (h : |(p₁:ℝ)-17/29| ≤ 1/2^(60+21*2:ℕ)+75012032/2^168)
    (h' : |(p₂:ℝ)-(17/29+1/2^90)| ≤ 1/2^(60+21*2:ℕ)+75012032/2^168) :
    (p₁:ℝ)+(1/2^(102:ℕ)+75012032/2^168) + 8/10^28 <
      (p₂:ℝ)-(1/2^(102:ℕ)+75012032/2^168) := by
  norm_num at h h' ⊢
  linarith only [(abs_le.mp h).2,(abs_le.mp h').1]

end Calibrate

end ThreeBody.Space.Newton.Ribbon.SevenRun
