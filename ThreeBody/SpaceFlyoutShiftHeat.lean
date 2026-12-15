module

public import ThreeBody.SpaceFlyoutShiftBatch

/-! # The small-energy error for every minimum, including contact launches -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Depth

/-- Comparing at a common initial speed transfers the sharper energy estimate
to all nearby trials even if their physical velocities blow up at a contact. -/
theorem heat_bound (F : Sweep p k) (hk : |k| ≤ 1/100000) (i : Pass) :
    |i.heat F + 2| ≤ 53/10000000 := by
  let g := Curve.constant F.trial.fast
  obtain ⟨G⟩ := g.pull g.result.1
  have H₀ := g.chosen G
  have ht : |k-g.tuned| ≤ 3/200000 := by
    linarith only [abs_sub k g.tuned,hk,H₀.tiny_k]
  have hm := i.compare F G ht (by norm_num)
  have hi : ∀ n, |thermal G n + 2| ≤ 1/200000 := fun n =>
    H₀.near_energy (G.date_pos n).le
  have hg : |i.heat G + 2| ≤ 1/200000 := by
    cases i with
    | atIndex n => exact hi n
    | final =>
      exact le_of_tendsto (((Pass.final_heat G).1.add_const 2).abs) (Eventually.of_forall hi)
  have htri := abs_add_le (i.heat F-i.heat G) (i.heat G+2)
  rw [←add_assoc,sub_add_cancel] at htri
  linarith only [htri,hm,hg]

/-- A request up to this distance has both solutions within the computational
box, even though uniqueness is with respect to the full admissible range. -/
def maximum : ℚ := 1/160000000000

theorem small_spin (F : Sweep p k) (hr : Pass.final.distance F ≤ (maximum:ℝ)) :
    |target p k| ≤ 1/200000 := by
  have hg := (Pass.final_heat F).2
  have he := mul_nonpos_of_nonpos_of_nonneg
    (show 2*Pass.final.heat F ≤ 0 by linarith only [hg.band.2]) (sq_nonneg (Pass.final.distance F))
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,hg.identity]
  norm_num [maximum] at hr
  linarith only [hr,he]

theorem small_launch (F : Sweep p k) (hr : Pass.final.distance F ≤ (maximum:ℝ)) :
    |k| ≤ 1/100000 := by
  have hv := (Cost.finish F.trial).trans (show 1/(200000*p) ≤ 1/200000 by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [F.trial.fast])
  have hj := small_spin F hr
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hj).1,(abs_le.mp hj).2]

end Tidal.Shooting.Shift

end ThreeBody.Space
