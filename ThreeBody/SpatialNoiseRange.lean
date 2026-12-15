module

public import ThreeBody.SpatialNoisePin

/-! # The exact interval of attainable probabilities under continuous monotone velocity changes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
variable {x y z : ℝ} {hp : 1 ≤ p}
/-- No randomization is required after drawing k. The error bound
applies on the whole line, and the map preserves the allowed interval. -/
def Adjustment (d : ℝ) (v : ℝ → ℝ) :=
  Continuous v ∧ Monotone v ∧ MapsTo v rightInterval rightInterval ∧ ∀ k, |v k-k| ≤ d

def chances (p d : ℝ) :=
  {x | ∃ v, Adjustment d v ∧ fraction (collision (fun _ => p) v) = x}

lemma Adjustment.perturb (h : Adjustment d v) (hp : 1 ≤ p) :
    Perturb p d (fun _ => p) v := by
  intro k _
  exact ⟨hp,by simpa using h.2.2.2 k⟩

lemma Adjustment.measurable (h : Adjustment d v) (hp : 1 ≤ p) (hd : d ≤ room) :
    MeasurableSet (collision (fun _ => p) v) :=
  measurable_collision (h.perturb hp) hd measurable_const h.1.measurable

variable (H : Signal p)
include H

theorem exact_range (h₀ : 0 ≤ d) (hd : d ≤ room) :
    chances p d = Icc 0 (44*10^12*d) := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg,bound H (hv.perturb H.one) h₀ hd⟩
  rintro ⟨hl,hu⟩
  let r := x/(44*10^12)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r ≤ d := (div_le_iff₀' (by norm_num : (0:ℝ) < 44*10^12)).mpr hu
  have ht := he.trans hd
  refine ⟨adjust H.one r 22,⟨adjust_continuous ..,adjust_monotone ..,
    fun _ hk => adjust_mem H le_rfl hk,fun k => (adjust_error H hr ht le_rfl k).trans he⟩,?_⟩
  rw [maximal H hr ht,area H hr ht]
  exact mul_div_cancel₀ _ (by norm_num)

theorem explicit_range : chances p (1/10^18) = Icc 0 (44/10^6) := by
  rw [exact_range H (by norm_num) (by norm_num [room])]
  norm_num

end Tidal.Shooting.Noise

end ThreeBody.Space
