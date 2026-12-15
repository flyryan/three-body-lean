module

public import ThreeBody.SpatialAverageCoefficient

/-! # A nonempty sequence of closest approaches in physical time -/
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
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open RadialPhase (Clock instant)

/-- Convergence along all actual local minima of the physical distance. -/
def minima (f : ℝ → Triple3) : Filter ℝ :=
  atTop ⊓ 𝓟 {t | IsLocalMin (lengthAt f) t}

lemma minima_top : minima f ≤ atTop := inf_le_left

lemma at_minima : ∀ᶠ t in minima f, IsLocalMin (lengthAt f) t :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma late_minima (g : Clock M f) : (minima f).NeBot := by
  apply frequently_iff_neBot.mp
  apply frequently_atTop.mpr
  intro a
  obtain ⟨_,_,hs⟩ := g.schedule
  obtain ⟨t,ht,hm⟩ := hs.later (b:=a)
  exact ⟨t,ht.le,hm⟩

lemma length_limit (g : Clock M f) : Tendsto (lengthAt f) (minima f) (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := g.depth
  have ht : Tendsto (fun t : ℝ => K/t^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (ht.mono_left minima_top)
  apply eventually_inf_principal.mpr
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with t h₁ h₂ hm
  exact (le_div_iff₀ (by positivity)).mpr (h₁ hm)

lemma energy_limit (g : Clock M f) :
    Tendsto (instant M g.e f) atTop (𝓝 (-(g.root^2)/2)) := g.energy.limit (by decide)

lemma denominator (g : Clock M f) :
    Tendsto (fun t => 2*gm M + 2*instant M g.e f t*lengthAt f t)
      (minima f) (𝓝 (2*gm M)) := by
  have h := (((energy_limit g).mono_left minima_top).const_mul (2:ℝ)).mul (length_limit g)
  simpa only [mul_zero,add_zero] using h.const_add (2*gm M)

end Tidal.Average

end ThreeBody.Space
