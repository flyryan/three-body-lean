module

public import ThreeBody.SpatialAnalyticWindowIsolation

/-! # A uniform positive lower bound near a nonzero collision size -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Safety
open scoped ENNReal NNReal
variable {ρ : ℝ≥0} {C₀ ε : ℝ}
  {j : FormalMultilinearSeries ℝ ℝ ℝ} {R₀ : ℝ≥0∞}

lemma larger (h : HasFPowerSeriesOnBall p j 0 R₀) (hb : Window.Bounded (term p) ρ C₀) :
    (ρ:ℝ≥0∞)≤j.radius := by
  apply j.le_radius_of_bound C₀
  intro n
  rw [←Window.norm h]
  exact hb n

lemma inside (h : HasFPowerSeriesOnBall p j 0 R₀)
    (hb : Window.Bounded (term p) ρ C₀) (hu : |u|<(ρ:ℝ)) :
    u∈Metric.eball (0:ℝ) j.radius := by
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs]
  exact ((ENNReal.ofReal_lt_coe_iff (abs_nonneg u)).mpr hu).trans_le (larger h hb)

lemma compare (h : HasFPowerSeriesOnBall p j 0 R₀) (hb : Window.Bounded (term p) ρ C₀)
    (hr : 0<(ρ:ℝ)) (hu : |u|≤(ρ:ℝ)/2) (n : ℕ) :
    ‖j (n+1) (fun _ => u)‖ ≤ C₀*(|u|/(ρ:ℝ))*(1/2)^n := by
  have h₁ := (j (n+1)).le_opNorm (fun _ => u)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs] at h₁
  apply h₁.trans
  have hm : ‖j (n+1)‖*(ρ:ℝ)^(n+1)≤C₀ := by rw [←Window.norm h]; exact hb _
  have hs : 0≤C₀ := (show 0≤‖j (n+1)‖*(ρ:ℝ)^(n+1) by positivity).trans hm
  calc
    _ = ‖j (n+1)‖*(ρ:ℝ)^(n+1)*(|u|/(ρ:ℝ))^(n+1) := by
      rw [mul_assoc,←mul_pow,mul_div_cancel₀ _ hr.ne']
    _ ≤ C₀*(|u|/(ρ:ℝ))^(n+1) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = C₀*(|u|/(ρ:ℝ))*(|u|/(ρ:ℝ))^n := by rw [pow_succ',←mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hr).mpr (by linarith)) n) (by positivity)

lemma bound (h : HasFPowerSeriesOnBall p j 0 R₀) (hb : Window.Bounded (term p) ρ C₀)
    (hr : 0<(ρ:ℝ)) (hu : |u|≤(ρ:ℝ)/2) :
    |j.sum u-p 0| ≤ C₀*(|u|/(ρ:ℝ))*2 := by
  have hs := j.hasSum (inside h hb (hu.trans_lt (by linarith)))
  have ht : HasSum (fun n : ℕ => j (n+1) (fun _ => u)) (j.sum u-p 0) := by
    apply (hasSum_nat_add_iff (f:=fun n => j n (fun _ => u)) 1).mpr
    rw [Finset.sum_range_one,h.coeff_zero,sub_add_cancel]
    exact hs
  rw [←Real.norm_eq_abs]
  exact ht.norm_le_of_bounded (hasSum_geometric_two.mul_left _) (compare h hb hr hu)

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
