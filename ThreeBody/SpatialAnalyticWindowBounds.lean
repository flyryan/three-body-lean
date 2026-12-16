module

public import ThreeBody.SpatialParametersLeast

/-! # Bounds for all scalar Taylor coefficients and a uniform interval of analyticity -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

variable {j : FormalMultilinearSeries ℝ ℝ ℝ} {R₀ : ℝ≥0∞}

def Bounded (J : ℕ → ℝ) (ρ : ℝ≥0) (C₀ : ℝ) : Prop :=
  ∀ n, ‖J n‖*(ρ:ℝ)^n≤C₀

theorem norm (h : HasFPowerSeriesOnBall p j 0 R₀) (n : ℕ) :
    ‖term p n‖=‖j n‖ := by
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hv : term p n=(j n fun _ => 1) := by
    rw [term,iteratedDeriv_eq_iteratedFDeriv,←h.factorial_smul (1:ℝ) n,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  rw [hv]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.norm_map (j n)

def shrink (m : ℕ) : ℝ≥0 := 1/((m:ℝ≥0)+1)

theorem shrink_pos (m : ℕ) : 0<shrink m := by unfold shrink; positivity

lemma bounded (h : AnalyticAt ℝ p 0) :
    ∃ m k : ℕ, Bounded (term p) (shrink m) k := by
  obtain ⟨j,R,hj⟩ := h
  obtain ⟨d,hd,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hj.r_pos.trans_le hj.r_le)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (ENNReal.coe_pos.mp hd)
  have hlt : (shrink m : ℝ≥0∞)<j.radius :=
    lt_trans (ENNReal.coe_lt_coe.mpr hm) hr
  obtain ⟨C,_,hc⟩ := j.norm_mul_pow_le_of_lt_radius hlt
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨m,k,fun n => ?_⟩
  rw [norm hj]
  exact (hc n).trans hk.le

lemma extend (h : AnalyticAt ℝ p 0) (hb : Bounded (term p) ρ C₀) :
    ∃ q : ℝ → ℝ, p =ᶠ[𝓝 0] q ∧ ∀ u : ℝ, |u| < ρ → AnalyticAt ℝ q u := by
  obtain ⟨j,R,hj⟩ := h
  have hr : (ρ:ℝ≥0∞)≤j.radius := j.le_radius_of_bound C₀ (by
    intro n
    rw [←norm hj]
    exact hb n)
  have hu := j.hasFPowerSeriesOnBall (hj.r_pos.trans_le hj.r_le)
  refine ⟨j.sum,?_,?_⟩
  · filter_upwards [Metric.eball_mem_nhds (0:ℝ) hj.r_pos] with u hv
    exact hj.unique (hu.mono hj.r_pos hj.r_le) hv
  intro u h'
  apply hu.analyticAt_of_mem
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_coe_iff (abs_nonneg u)).mpr h') hr

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
