module

public import ThreeBody.SpatialAliasExact

/-! # A single sharp threshold, including equality -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

/-- The supremum is attained. No tangency or numerical root assumption
enters its definition. -/
def threshold : ℝ := sSup {q : ℝ | Safe q}

lemma closed : IsClosed {q : ℝ | Safe q} := by
  unfold Safe
  simp only [ofPred_forall]
  refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  unfold Axial.gap gain
  exact isClosed_le continuous_const (by fun_prop)

lemma bounded : BddAbove {q : ℝ | Safe q} := by
  refine ⟨672/100,fun q h => le_of_not_gt fun he => ?_⟩
  exact Axial.failure (safe_mono h (by norm_num) he.le)

lemma attained : Safe threshold :=
  closed.csSup_mem ⟨6719/1000,safe_limit⟩ bounded

lemma boundary (hq : 0 < q) : Safe q ↔ q≤threshold :=
  ⟨fun h => le_csSup bounded h,safe_mono attained hq⟩

theorem universal_iff (hq : 0 < q) : Universal q ↔ q≤threshold :=
  (exact_test hq).trans (boundary hq)

theorem restricted_iff (hq : 0 < q) : Restricted q ↔ q≤threshold :=
  (restricted_test hq).trans (boundary hq)

theorem lower : 6719/1000 ≤ threshold :=
  (boundary (by norm_num)).mp safe_limit

theorem upper : threshold < 672/100 :=
  lt_of_not_ge fun h => Axial.failure ((boundary (by norm_num)).mpr h)

theorem beyond (h : threshold < q) :
    ∃ M N : Masses, ratioOf M=q ∧ M.G=1 ∧ N.G=1 ∧ M.m₂>M.m₃ ∧ N.m₂>N.m₃ ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g w, Example M N P V Q W D F f g t w := by
  have hq : 0 < q := by linarith only [lower,h]
  exact examples hq (fun he => h.not_ge ((boundary hq).mp he))

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
