module

public import ThreeBody.SpatialKeplerFrame

/-! # The limiting mean motion with an inverse cubic error -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

def energyRoot (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  root (gm M) (pair (f t)) (pair (deriv f t))

def clock (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  freq (gm M) (pair (f t)) (pair (deriv f t))

lemma Tracks.div_const {x y : ℝ → ℝ} (h : Tracks n x y) (a : ℝ) :
    Tracks n (fun t => x t/a) (fun t => y t/a) :=
  (h.error.div_const a).eq (Eventually.of_forall fun _ => sub_div _ _ _)

lemma square_root_rate {F G : ℝ → ℝ} (ha : 0 < a)
    (hp : ∀ᶠ t in atTop, 0 ≤ F t ∧ a ≤ G t)
    (h : Tracks n (fun t => F t ^ 2) (fun t => G t ^ 2)) :
    Tracks n F G := by
  refine (h.error.div ha (m:=fun t => F t+G t) ?_).eq ?_
  · exact hp.mono fun _ h => h.2.trans (le_add_of_nonneg_left h.1)
  filter_upwards [hp] with t ht
  have hq : 0 < F t+G t := add_pos_of_nonneg_of_pos ht.1 (ha.trans_le ht.2)
  rw [div_eq_iff hq.ne']
  ring

variable (h : Departure M f)
include h

lemma Departure.states :
    ∀ᶠ t in atTop, BoundState (gm M) (pair (f t)) (pair (deriv f t)) := by
  filter_upwards [h.radial,h.bound_energy] with t ht he
  have hp := div_pos (gm_pos M) h.bounds.length
  refine ⟨gm_pos _,h.bounds.lower.trans_le ht,?_⟩
  rw [mul_div_assoc]
  unfold specific at he
  linarith only [hp,he]

lemma Departure.root_id :
    ∀ᶠ t in atTop, energyRoot M f t ^ 2 = -2*specific M (f t) (deriv f t) := by
  filter_upwards [h.states] with t ht
  rw [energyRoot,ht.sq,specific]
  ring

lemma Departure.root_limit :
    ∃ K : ℝ, 0 < K ∧ Tracks 3 (energyRoot M f) (fun _ => K) := by
  obtain ⟨e,he,hk⟩ := h.energy
  have hn := he.trans_lt (neg_neg_of_pos (div_pos (gm_pos M) h.bounds.length))
  have hp : 0 < -2*e := mul_pos_of_neg_of_neg (by norm_num) hn
  refine ⟨√(-2*e),Real.sqrt_pos.mpr hp,square_root_rate (Real.sqrt_pos.mpr hp) ?_ ?_⟩
  · exact h.states.mono fun _ ht => ⟨ht.positive.le,le_rfl⟩
  refine (hk.error.const_mul (-2)).eq ?_
  filter_upwards [h.root_id] with t ht
  rw [ht,Real.sq_sqrt hp.le]
  ring

lemma Departure.frequencies :
    ∃ K : ℝ, 0 < K ∧ Tracks 3 (energyRoot M f) (fun _ => K) ∧
      Tracks 3 (clock M f) (fun _ => K^3/gm M) := by
  obtain ⟨K,hK,hk⟩ := h.root_limit
  have hb := Decay.tendsto_bound (hk.limit (by decide))
  have hh := (hk.mul hk hb (fixed K)).mul hk (hb.mul hb) (fixed K)
  refine ⟨K,hK,hk,?_⟩
  change Tracks 3 (fun t => clock M f t) (fun _ => K^3/gm M)
  simpa only [clock,freq,energyRoot,pow_succ,pow_zero,one_mul] using hh.div_const (gm M)

end Tidal.Scattering

end ThreeBody.Space
