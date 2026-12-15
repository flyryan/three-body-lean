module

public import ThreeBody.SpatialAverageExpansion

/-! # A bounded primitive after subtraction of the periodic mean -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def primitive (g : ℝ → V) (t : ℝ) : V := ∫ s in (0:ℝ)..t, g s

lemma slope {g : ℝ → V} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (primitive g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

omit [CompleteSpace V] in
lemma zero_rate {g : ℝ → V} (hg : ∀ t, HasDerivAt g 0 t) (a b : ℝ) : g a = g b :=
  is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) a b

lemma cumulative {g : ℝ → V} (hg : Continuous g) (hp : Function.Periodic g T) (t : ℝ) :
    primitive g (t+T) - primitive g t = primitive g T := by
  let F := fun t => primitive g (t+T) - primitive g t
  have h : ∀ x, HasDerivAt F 0 x := by
    intro x
    have hs := (slope hg (x+T)).scomp x ((hasDerivAt_id' x).add_const T)
    simpa only [hp x,one_smul,sub_self,Function.comp_def] using! hs.sub (slope hg x)
  simpa [F,primitive] using zero_rate h t 0

def meanValue (g : ℝ → V) (T : ℝ) := T⁻¹ • primitive g T

/-- Subtracting this mean leaves a function with a bounded antiderivative. -/
theorem remove_mean {g : ℝ → V} (hg : Continuous g) (hp : Function.Periodic g T)
    (ht : 0 < T) :
    ∃ P : ℝ → V, (∃ K, ∀ t, ‖P t‖ ≤ K) ∧
      ∀ t, HasDerivAt P (g t - meanValue g T) t := by
  let P := fun t => primitive g t - t • meanValue g T
  have hd (t : ℝ) : HasDerivAt P (g t-meanValue g T) t := by
    simpa only [one_smul] using! (slope hg t).sub ((hasDerivAt_id' t).smul_const (meanValue g T))
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hper : Function.Periodic P T := by
    intro t
    dsimp [P,meanValue]
    rw [add_smul,smul_inv_smul₀ ht.ne',←cumulative hg hp t]
    abel
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := (hper.compact_of_continuous ht.ne' hc).exists_isMaxOn
    (range_nonempty _) continuous_norm.continuousOn
  exact ⟨P,⟨‖P s‖,fun t => hs (mem_range_self t)⟩,hd⟩

end Tidal.Average

end ThreeBody.Space
