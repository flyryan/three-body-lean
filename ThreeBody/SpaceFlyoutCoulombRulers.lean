module

public import ThreeBody.SpaceFlyoutCoulombPace

/-! # From velocities and relative distances to the edge tests -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

lemma ratio_length (h : RelativeVelocity f U) :
    Tendsto (fun t => lengthAt f t/t) atTop (𝓝 ‖U‖) := by
  apply h.2.norm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,div_eq_inv_mul]
  rfl

lemma fast_edge (h : Separate f) : Shows f .fast := by
  obtain ⟨U,hu,h⟩ := h
  obtain ⟨a,ha,hb⟩ := exists_between hu
  refine ⟨a,ha,?_⟩
  filter_upwards [(ratio_length h).eventually (lt_mem_nhds hb),
    eventually_gt_atTop (0:ℝ)] with t ht hp
  exact ((lt_div_iff₀ hp).mp ht).le

lemma cube_diverges (ha : 0 < a) (h : Tendsto (fun t => p t^3/t^2) atTop (𝓝 a)) :
    Tendsto p atTop atTop := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  apply tendsto_atTop.2
  intro c
  filter_upwards [h.eventually (lt_mem_nhds hb'),eventually_gt_atTop (0:ℝ),
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hb).eventually
      (eventually_ge_atTop (c^3))] with t ht hp hv
  exact ((Odd.strictMono_pow (by decide : Odd 3)).le_iff_le).mp
    (hv.trans ((lt_div_iff₀ (sq_pos_of_pos hp)).mp ht).le)

lemma marginal_edge (h : Marginal M f) : Shows f .slow := by
  refine ⟨cube_diverges (mul_pos (by norm_num) (gm_pos M)) h.2,?_⟩
  simpa only [norm_zero] using ratio_length h.1

lemma large_pair (h : Ejected D f) : Shows (rot f) .fast ∧ Shows (rot (rot f)) .fast := by
  obtain ⟨T,c,hc,_,hh⟩ := h
  have hl : ∀ᶠ t in atTop, c*t ≤ lengthAt (rot f) t ∧ c*t ≤ lengthAt (rot (rot f)) t := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have he := hh t ht
    rw [Forward.split_sep,le_min_iff] at he
    exact he
  exact ⟨⟨c,hc,hl.mono fun _ h => h.1⟩,⟨c,hc,hl.mono fun _ h => h.2⟩⟩

lemma outer_edge (j : Drifting.Remote M e D f) (hn : ¬ Ejected D f)
    {g : ℝ → Triple3} (h : ∀ t, |lengthAt g t - rho M f t| ≤ lengthAt f t) :
    Shows g .slow := by
  let L := Ejection.scale M e
  constructor
  · apply tendsto_atTop.2
    intro b
    filter_upwards [j.inner,j.outside.eventually
      (eventually_ge_atTop (b+L))] with t hi ht
    have hh : |lengthAt g t-rho M f t| ≤ L := (h t).trans hi
    linarith only [(abs_le.mp hh).1,ht]
  have hx := Channel.ratio (j.derivatives.mono fun _ ht => ht.2.1) (j.slow hn)
  have hl := hx.add ((tendsto_id (α:=ℝ)).const_div_atTop L)
  rw [add_zero] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (norm_nonneg _) ht.le
  filter_upwards [j.inner,eventually_gt_atTop (0:ℝ)] with t hi ht
  rw [id,←add_div]
  apply div_le_div_of_nonneg_right _ ht.le
  have hh : |lengthAt g t-rho M f t| ≤ L := (h t).trans hi
  linarith only [(abs_le.mp hh).2]

lemma slow_pair (j : Drifting.Remote M e D f) (hn : ¬ Ejected D f) :
    Shows (rot f) .slow ∧ Shows (rot (rot f)) .slow := by
  refine ⟨outer_edge j hn ?_,outer_edge j hn (fun t => Ejection.near_left M (f t))⟩
  intro t
  change |‖(f t).1-(f t).2.2‖-rho M f t| ≤ _
  rw [norm_sub_rev]
  exact Ejection.near_right _ _

end Inertia

end Tidal.LongRange

end ThreeBody.Space
