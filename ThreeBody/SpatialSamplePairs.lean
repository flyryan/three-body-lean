module

public import ThreeBody.SpatialTwoDozenSharp
public import ThreeBody.SpatialShortThreshold

/-! # Distinguishing two candidates by one size measurement -/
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

def Decides (X : Trial t) (r₀ : Prior) (m : ℕ) : Prop :=
  ∀ Y Z : Trial t, fits r₀ X Y → fits r₀ X Z → Y.agrees Z m → same X.mass Y Z

def Margin (X : Trial t) (r₀ : Prior) (m : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≠] t, (∀ Y, fits r₀ X Y → s∈Y.life) ∧
    ∀ Y Z, fits r₀ X Y → fits r₀ X Z →
      (|Y.size s-Z.size s| ≤ c*|s-t|^((m:ℝ)/3) ↔ same X.mass Y Z)

lemma weaker (hm : Y.mass=M) (hn : Z.mass=M) (hh : same M Y Z) : Y.same Z := by
  unfold Double.Trial.same
  rw [hm,hn]
  exact FixedOrbit.same hh

lemma match_center (h : fits r₀ X Y) : X.size t=Y.size t := by
  have he := h.2.2 0 r₀.basic.1
  simpa [Parameters.signal,Sweep.readings,term_zero,chart] using he

lemma pair (he : Y.size t=Z.size t) (hd : ¬Y.agrees Z m) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ s in 𝓝[≠] t, c*|s-t|^((m:ℝ)/3) < |Y.size s-Z.size s| := by
  obtain ⟨_,h₀⟩ := all_pairs
  obtain ⟨n,_,d,hc⟩ := h₀ Y Z he fun h => hd (chart_record h Y.valid Y.inside _).2
  have hn : n≤m := by
    by_contra! h
    exact hd ((term_jet _ _ _ _ _).mpr (fun i hi => hc.previous i (hi.trans_lt h)))
  have hp := abs_pos.mpr hc.nonzero
  refine ⟨|d|/2,_root_.half_pos hp,?_⟩
  have hw : ∀ᶠ s in 𝓝[≠] t, |s-t| < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t one_pos)] with s hs
    simpa only [Metric.mem_ball,Real.dist_eq] using hs
  filter_upwards [hc.limit.eventually (lt_mem_nhds (half_lt_self hp)),hw,
    self_mem_nhdsWithin] with s hs hu ht
  have hv := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from ht))
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hv hu.le
    (show (n:ℝ)/3 ≤ (m:ℝ)/3 by gcongr)
  have h₂ := (lt_div_iff₀ (Real.rpow_pos_of_pos hv ((n:ℝ)/3))).mp hs
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (_root_.half_pos hp).le) h₂

lemma near_pair (hy : fits r₀ X Y) (hz : fits r₀ X Z) (m : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ s in 𝓝[≠] t,
      |Y.size s-Z.size s| ≤ c*|s-t|^((m:ℝ)/3) → Y.agrees Z m := by
  by_cases hd : Y.agrees Z m
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ => hd⟩
  obtain ⟨c,hc,h⟩ := pair ((match_center hy).symm.trans (match_center hz)) hd
  exact ⟨c,hc,h.mono fun _ hh hk => (hh.not_ge hk).elim⟩

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
