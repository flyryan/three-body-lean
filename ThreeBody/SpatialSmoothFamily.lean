module

public import ThreeBody.SpatialSmoothField

/-! # Differentiability of signed spin at any fixed regular time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

/-- The extension outside the allowed launch interval is immaterial. -/
def sample (H : Curve φ) (k : ℝ) (s : ℝ) : Data := by
  classical
  exact if h : |k| ≤ 1/100 then data (Classical.choice (H.pull h)) s else 0

lemma interior (hk : |k| < 1/100) : ∀ᶠ a : ℝ in 𝓝 k, |a| ≤ 1/100 :=
  ((continuous_abs.tendsto k).eventually (gt_mem_nhds hk)).mono (fun _ h => le_of_lt h)

variable (H : Curve φ)
include H

lemma sample_eq (h : |k| ≤ 1/100) :
    ∃ G : Sweep (φ k) k, sample H k = data G := by
  refine ⟨Classical.choice (H.pull h),funext fun t => ?_⟩
  rw [sample,dite_eq_left h]

lemma smooth_start (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) :
    ContDiffAt ℝ 1 (fun a => sample H a 0) k := by
  have h : ContDiffAt ℝ 1 (fun a => initialData (φ a) a) k := by
    unfold initialData pack
    fun_prop
  apply h.congr_of_eventuallyEq
  filter_upwards [interior hk] with u hu
  obtain ⟨G,hG⟩ := sample_eq H hu
  rw [hG,starts]

theorem physical_family (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) (ht : 0 ≤ T) :
    Family field (sample H) k T := by
  refine ⟨ht,?_,?_,⟨_,(smooth_start H hk hv).hasStrictDerivAt_deriv (by norm_num)⟩⟩
  · filter_upwards [interior hk] with u hu
    obtain ⟨G,hG⟩ := sample_eq H hu
    rw [hG]
    exact fun _ hs => equation G hs.1
  obtain ⟨G,hG⟩ := sample_eq H hk.le
  rw [hG]
  exact fun _ hs => smooth G hs.1

def finiteSpin (s k : ℝ) := (sample H k s).2.2

theorem finite_spin (hk : |k| < 1/100) (hv : ContDiffAt ℝ 1 φ k) (ht : 0 ≤ T) :
    ∃ v, HasStrictDerivAt (finiteSpin H T) v k := by
  obtain ⟨v,hh⟩ := (physical_family H hk hv ht).terminal
  have ht := strict.mp hh
  have hp := (continuous_snd.tendsto v.2).comp ((continuous_snd.tendsto v).comp ht)
  exact ⟨v.2.2,strict.mpr hp⟩

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
