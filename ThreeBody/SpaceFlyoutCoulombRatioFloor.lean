module

public import ThreeBody.SpaceFlyoutCoulombEventual

/-! # Finite expansion measure prevents later approaches to a binary shape -/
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

namespace Forward
variable (j : Forward M e D f)

include j

lemma portion_floor (hb : ¬Tendsto (score M e f) atTop atTop) :
    ∃ a > 0, ∀ᶠ t in atTop, a ≤ portion M f t := by
  obtain ⟨a,ha,hl⟩ := j.finite_level hb
  have hk := kappa_pos M
  have ha' := hk.trans_le ha
  let b := a+2*kappa M
  have h₀ : 0 < b := by unfold b; positivity
  have hc := cutoff_pos M h₀
  let δ := kappa M * cutoff M b / 16
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨cutoff M b/2,div_pos hc two_pos,?_⟩
  have hh : a < b-kappa M := by unfold b; linarith only [hk]
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hl.eventually_lt_const hh).and (hl.eventually_lt_const (lt_add_of_pos_right a hd)))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ),j.expanding,j.floor,
    hl.eventually_const_lt (sub_lt_self a hd)] with s hs hs' hj hf hw
  obtain ⟨t,⟨ho,hr⟩,ht⟩ := ((j.ordinary_often hb hk).and_eventually
    (eventually_ge_atTop s)).exists
  have hp := j.floor_edge (hs'.trans ht) ho h₀
    (by linarith only [hr,(hT t (hs.trans ht)).1])
  obtain ⟨u,hu,hi⟩ := j.edge_change hs' hj hf h₀
    (fun _ h => (hT _ (hs.trans h)).1.le) ht hp
  have he := (hT u (hs.trans hu.1)).2
  apply le_of_mul_le_mul_left _ hk
  unfold δ at he hw
  linarith only [hi,he,hw]

theorem edge_floor (hb : ¬Tendsto (score M e f) atTop atTop) :
    ∃ c > 0, ∀ᶠ t in atTop, c*radiusAt M f t ≤ lengthAt f t := by
  obtain ⟨a,ha,h⟩ := j.portion_floor hb
  have hm := inner_pos M
  refine ⟨√(a / innerMass M),Real.sqrt_pos.mpr (div_pos ha hm),?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (div_pos ha hm).le,j.rad_sq ht,
    div_mul_eq_mul_div,div_le_iff₀ hm,mul_comm _ (innerMass M)]
  exact (le_div_iff₀ (j.pos ht)).mp hl

theorem large (hb : ¬Tendsto (score M e f) atTop atTop) :
    Tendsto (lengthAt f) atTop atTop := by
  obtain ⟨c,hc,h⟩ := j.edge_floor hb
  exact tendsto_atTop_mono' atTop h (j.unbounded.const_mul_atTop hc)

theorem contact_growth (hc : Contacts f) :
    Tendsto (score M e f) atTop atTop := by
  by_contra h
  exact hc.excludes ((j.large h).eventually (eventually_gt_atTop 0))

end Forward

end Tidal.LongRange

end ThreeBody.Space
