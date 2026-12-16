module

public import ThreeBody.SpatialWeighExamples
public import ThreeBody.SpaceFlyoutInput

/-! # The measured values for the exact right-triangle starting configurations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


namespace Rational
variable {r α : Data}

theorem applies (H : MaximalFlight M P 0 D f) (hr : valid r)
    (hp : distances P = lift r) :
    Acceleration f = lift α ↔ Fits M (lift r) (lift α) := by
  constructor
  · intro he
    exact ⟨P,D,f,H,hp,he⟩
  intro hw
  have ha := (valid_iff r).mp hr
  obtain ⟨hs,hn⟩ := ha.geometry hp
  have h := six_formula H hs hn
  rw [hp] at h
  exact release_injective ha (h.trans ((compatible ha).mp hw).symm)

lemma first_lengths : distances Seven.initial = lift first := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num [first,lift])).mp <;>
    norm_num [distances,norm3,Seven.initial,Seven.vector,first,lift]

lemma second_lengths : distances Newton.Pythagoras.initial = lift second := by
  obtain ⟨h,g,k⟩ := Newton.Pythagoras.side_lengths
  simp only [distances,h,g,norm_sub_rev Newton.Pythagoras.initial.1 Newton.Pythagoras.initial.2.2,k]
  norm_num [second,lift]

/-- Every compatible solution from the first physical release gives
precisely the rational inputs of the first calculation. -/
theorem burrau (H : MaximalFlight Seven.masses Seven.initial 0 D f) :
    Acceleration f = lift firstRate := by
  apply (applies H (by norm_num [valid,first]) first_lengths).mpr
  exact (all_first _).mpr (by norm_num [Parameters,Seven.masses])

theorem pythagoras (H : MaximalFlight Newton.Pythagoras.system Newton.Pythagoras.initial 0 D f) :
    Acceleration f = lift secondRate := by
  apply (applies H (by norm_num [valid,second]) second_lengths).mpr
  exact (all_second _).mpr (by norm_num [Parameters,Newton.Pythagoras.system])

end Rational

end ThreeBody.Space.Weighing
