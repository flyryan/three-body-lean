module

public import ThreeBody.SpatialAnalyticSafetyBound
public import ThreeBody.SpatialAnalyticWindowCommon

/-! # A common interval protected from vanishing size -/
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

open Lift.Window (back)

def reach (ρ : ℝ≥0) (C₀ ε : ℝ) : ℝ≥0 :=
  (min ((ρ:ℝ)/2) (ε*(ρ:ℝ)/(4*C₀))).toNNReal

lemma reach_eq (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) :
    (reach ρ C₀ ε:ℝ)=min ((ρ:ℝ)/2) (ε*(ρ:ℝ)/(4*C₀)) := by
  exact Real.coe_toNNReal _ (by positivity)

lemma reach_lt (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) :
    0<(reach ρ C₀ ε:ℝ) ∧ (reach ρ C₀ ε:ℝ)<ρ := by
  have ha : 0<(ρ:ℝ) := hr
  rw [reach_eq hr hc he]
  exact ⟨by positivity,lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

lemma floor (h : HasFPowerSeriesOnBall p j 0 R₀) (hb : Window.Bounded (term p) ρ C₀)
    (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) (hp : ε≤p 0)
    (hu : |u|<(reach ρ C₀ ε:ℝ)) : ε/2≤j.sum u := by
  rw [reach_eq hr hc he,lt_min_iff] at hu
  have ha : 0<(ρ:ℝ) := hr
  have hh := (abs_le.mp (bound h hb ha hu.1.le)).1
  have h₀ : C₀*(|u|/(ρ:ℝ))*2<ε/2 := by
    have := (lt_div_iff₀ (by positivity : 0<4*C₀)).mp hu.2
    field_simp
    linarith
  linarith

def disk (t δ : ℝ) := Metric.ball t (δ^3)

lemma disk_connected (t δ : ℝ) : IsPreconnected (disk t δ) := by
  unfold disk
  rw [Real.ball_eq_Ioo]
  exact isPreconnected_Ioo

lemma disk_inside (hs : s∈disk t (ρ:ℝ)) : |back t s|<ρ := by
  apply Window.radius
  rwa [disk,Metric.mem_ball,Real.dist_eq] at hs

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
