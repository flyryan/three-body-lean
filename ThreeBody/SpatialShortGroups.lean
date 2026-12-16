module

public import ThreeBody.SpatialInfiniteLeast
public import ThreeBody.SpatialWindowSharpBudget

/-! # Uniform separation of a finite group of size predictions -/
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

open Measurement
namespace Resolve

variable {X Y Z : Trial t} {ι : Type*} {m : ℕ}

def Same (X Y : Trial t) :=
  Signal.SameRecord X.mass Y.mass X.life Y.life X.path Y.path

lemma center (h : X.agrees Y n) : X.size t=Y.size t := by
  have he := (term_jet _ _ _ _ _).mp h 0 (Nat.zero_le _)
  simpa [term_zero,chart] using he

/-- A common exponent covers every physically possible pair with a binary collision. -/
lemma either (hm : Controls m) (hx : X.hit) (he : X.size t=Y.size t) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ s in 𝓝[≠] t,
      |X.size s-Y.size s| ≤ c*|s-t|^((m:ℝ)/3) → Same X Y := by
  by_cases hd : Same X Y
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ => hd⟩
  obtain ⟨_,h₀⟩ := all_pairs
  obtain ⟨n,_,d,hc⟩ := h₀ X Y he hd
  have hn : n≤m := by
    by_contra! h
    exact hd ((hm _ _ hx).mp ((term_jet _ _ _ _ _).mpr
      (fun i hi => hc.previous i (hi.trans_lt h))))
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
  intro h
  exact (h₂.not_ge (h.trans (mul_le_mul_of_nonneg_left h₁ (_root_.half_pos hp).le))).elim

lemma group [Finite ι] [Nonempty ι] (hm : Controls m) (xs : ι → Trial t)
    (hx : ∀ i, (xs i).hit)
    (hc : ∀ i j, (xs i).size t=(xs j).size t) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ s in 𝓝[≠] t,
      (∀ i, s∈(xs i).life) ∧
      (∀ i j, |(xs i).size s-(xs j).size s| ≤ c*|s-t|^((m:ℝ)/3) →
        Same (xs i) (xs j)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hh (a : ι × ι) := either (X:=xs a.1) (Y:=xs a.2) hm (hx _) (hc _ _)
  choose d hd hw using hh
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  refine ⟨d r,hd r,?_⟩
  have hi : ∀ᶠ s in 𝓝[≠] t, ∀ i, s∈(xs i).life :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      ((xs i).valid.flight.isOpen.mem_nhds (xs i).inside)
  filter_upwards [hi,eventually_all.mpr hw] with s h₁ h₂
  refine ⟨h₁,fun i j h => h₂ (i,j) ?_⟩
  exact h.trans (mul_le_mul_of_nonneg_right (hr _ (Finset.mem_univ _))
    (Real.rpow_nonneg (abs_nonneg _) _))

end Resolve
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
