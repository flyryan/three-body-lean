module

public import ThreeBody.SpatialPassageWitness

/-! # The full spatial box about the 36–77–85 release -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Newton.Pythagoras
open Beyond (ratio)

lemma right_size : ‖initial‖ ≤ 99 := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    norm_num [initial,Seven.vector]

lemma right_small (hp : Perturbed Q V) :
    ‖initialSpin system Q V‖^2 < ratio system ^ 2 * gm system * (1/1000) := by
  have hb : noise ≤ 1/10000000 := by norm_num [noise]
  have hr : ratio system ≤ 2 := by norm_num [ratio,left,right,Masses.total,system]
  have hh := box_bound hb hp.position hp.velocity right_size hr
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_lt
    (by norm_num [ratio,left,right,Masses.total,system,gm])

theorem second_box (cert : Route firstBox finalBox) (hp : Perturbed Q V) :
    ∃! f, Witness system (1/1000) Q V f := by
  obtain ⟨D,f,H⟩ := ThreeBody.Space.spatial system Q V hp.ordinary
  obtain ⟨D',F,H'⟩ := ThreeBody.Space.spatial system Q (-V) hp.ordinary
  have ha (t : ℝ) : t ∈ D ∧ Newton.Apart (f t) (1/1000) := by
    rcases le_total 0 t with ht|ht
    · exact (cert.leave hp H).clear t ht
    obtain ⟨hs,hc⟩ := (cert.leave hp.neg H').clear (-t) (neg_nonneg.mpr ht)
    have hh := flip_future hp.ordinary H H' hs
    rw [neg_neg] at hh
    rw [hh.2]
    exact ⟨hh.1,hc⟩
  obtain ⟨ht,hh⟩ := (cert.detection hp H).2.2 162 le_rfl
  exact witness H (by norm_num) ha (hh.hyperbolic ht H) (right_small hp)

end Tidal.Passage

end ThreeBody.Space
