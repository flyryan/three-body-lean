module

public import ThreeBody.SpatialPassageWitness

/-! # The full spatial box about the Burrau release -/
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
open Seven (masses initial)
open Beyond (ratio)
open Newton.Family (Box9)

lemma burrau_size : ‖initial‖ ≤ 99 := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm3]
    norm_num [initial,Seven.vector]

lemma burrau_small (hp : Box9 (1/2^1200) Q initial) (hv : Box9 (1/2^1200) V 0) :
    ‖initialSpin masses Q V‖^2 < ratio masses ^ 2 * gm masses * (1/2500) := by
  have hb : 1/(2:ℝ)^1200 ≤ 1/10000000 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (10000000:ℝ) ≤ 2^24)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (24:ℕ) ≤ 1200)))
  have hr : ratio masses ≤ 2 := by norm_num [ratio,left,right,Masses.total,masses]
  exact (pow_le_pow_left₀ (norm_nonneg _) (box_bound hb hp hv burrau_size hr) 2).trans_lt
    (by norm_num [ratio,left,right,Masses.total,masses,gm])

theorem first_box (cert : Newton.Radix.Ledger Newton.Radix.release Newton.Burrau.terminal)
    (hp : Box9 (1/2^1200) Q initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Witness masses (1/2500) Q V f := by
  have nr : Nearby ((1/2^1200:ℚ):ℝ) Q V :=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  have hb : ReachesBox (1/2^1200) := fun A ha => cert.near A ha
  obtain ⟨D,f,H⟩ := ThreeBody.Space.spatial masses Q V nr.ordinary
  have hr : Reaches Q V := hb.specialize nr
  have hs := hr.both (hb.specialize nr.neg) nr.ordinary nr.energy H
  obtain ⟨ht,hT⟩ := Detection.burrau_time hb nr H
  exact witness H (by norm_num) (fun t => ⟨(hs t).1,(hs t).2.1⟩)
    (hT.hyperbolic ht H) (burrau_small hp hv)

end Tidal.Passage

end ThreeBody.Space
