module

public import ThreeBody.SpatialSampleMargin

/-! # Error powers for a single observation in ordinary time -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

/-- One datum is useful if every two matching predictions within the
stated error of the same observation describe the very same motion. -/
def Reliable (X : Trial t) (r₀ : Prior) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ s in 𝓝[≠] t, (∀ Y, fits r₀ X Y → s∈Y.life) ∧
    ∀ (b : ℝ) Y Z, fits r₀ X Y → fits r₀ X Z →
      |Y.size s-b| ≤ c*|s-t|^α → |Z.size s-b| ≤ c*|s-t|^α → same X.mass Y Z

lemma sufficient (h : Margin X r₀ m c) (hc : 0<c) (ha : (m:ℝ)/3 ≤ α) :
    Reliable X r₀ α := by
  have hw : ∀ᶠ s in 𝓝[≠] t, |s-t| < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t one_pos)] with s hs
    simpa only [Metric.mem_ball,Real.dist_eq] using hs
  refine ⟨c/2,_root_.half_pos hc,?_⟩
  filter_upwards [h,hw,self_mem_nhdsWithin] with s hs hu ht
  have hv := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from ht))
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hv hu.le ha) hc.le
  refine ⟨hs.1,?_⟩
  intro b Y Z hy hz he hf
  apply (hs.2 _ _ hy hz).mp
  rw [abs_le]
  rw [abs_le] at he hf
  constructor <;> linarith only [he,hf,h₁]

lemma disappear (h : Y.agrees Z m) (ha : α < ((m+1:ℕ):ℝ)/3) :
    Tendsto (fun s => |Y.size s-Z.size s|/|s-t|^α) (𝓝[≠] t) (𝓝 0) := by
  have he := (term_jet _ _ _ _ _).mp h
  have hp := analytic_chart Y.valid (regular_launch Y.valid) Y.inside
  have hq := analytic_chart Z.valid (regular_launch Z.valid) Z.inside
  have lim := first_term (q₁:=Y.size) (q₂:=Z.size) hp hq (n:=m+1)
    (fun i hi => he i (by omega)) rfl
  let a₀ := ((m+1:ℕ):ℝ)/3
  have hv : 0 < a₀-α := sub_pos.mpr ha
  have hz : Tendsto (fun s => |s-t|^(a₀-α)) (𝓝[≠] t) (𝓝 0) := by
    have hu : Tendsto (fun s => |s-t|) (𝓝[≠] t) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:={t}ᶜ)
        (tendsto_id (α:=ℝ) (x:=𝓝 t))).sub (tendsto_const_nhds (x:=t))).abs
    simpa only [Function.comp_def,Real.zero_rpow hv.ne'] using
      (Real.continuousAt_rpow_const 0 _ (.inr hv.le)).tendsto.comp hu
  have hh := lim.mul hz
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ht := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from hs))
  simp only [a₀,Real.rpow_sub ht]
  field_simp [(Real.rpow_pos_of_pos ht _).ne']

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
