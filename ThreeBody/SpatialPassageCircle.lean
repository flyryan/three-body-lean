module

public import ThreeBody.SpatialPassageComparison

/-! # When a speed on a translated Kepler orbit is constant -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Scattering (Binary Quantified)
variable {X Y : ℝ → E}

lemma fix_norm {Z : ℝ → E} {c : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt (fun s => ‖Z s‖^2) (c t) t) :
    (∃ r, ∀ t, ‖Z t‖ = r) ↔ ∀ t, c t = 0 := by
  constructor
  · rintro ⟨r,h⟩ t
    have he := hr t
    simp only [h] at he
    exact he.unique (hasDerivAt_const t (r^2))
  intro hc
  refine ⟨‖Z 0‖,fun t => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact Average.zero_rate (g:=fun s => ‖Z s‖^2) (fun t => (hc t) ▸ hr t) t 0

def Circle (X : ℝ → E) (W : E) : Prop :=
  (∃ r, ∀ t, ‖X t‖ = r) ∧ ∀ t, ⟪W,X t⟫ = 0

variable (g : Comparison M f X Y W T)
include g

theorem speed_test (k : ℝ) (i : Side)
    (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V) :
    speedLimit f i ↔ fixedNorm Y W k := by
  have hh := translate g k i hs
  constructor
  · rintro ⟨c,hc⟩
    have hz := (hc.sub hh).sub_const c
    simp only [sub_sub_cancel,sub_zero,sub_self] at hz
    have hp : Function.Periodic (fun t => ‖W+k • Y t‖-c) T :=
      fun t => by dsimp only;rw [(g.law.cycle t).2]
    exact ⟨c,fun t => sub_eq_zero.mp (Scattering.periodic_zero hp g.law.duration hz t)⟩
  rintro ⟨c,hc⟩
  have ht := hh.add_const c
  exact ⟨c,by simpa only [hc,sub_add_cancel,zero_add] using! ht⟩

lemma fixed_iff {k : ℝ} (hk : k ≠ 0) :
    fixedNorm Y W k ↔ ∀ t, ⟪W,X t⟫ + k*⟪Y t,X t⟫ = 0 := by
  have hd (t : ℝ) := (((g.law.force t).const_smul k).const_add W).norm_sq
  rw [fixedNorm,fix_norm (Z:=fun t => W+k • Y t) hd]
  apply forall_congr'
  intro t
  have hp := (g.law.clear t).ne'
  have hm := (gm_pos M).ne'
  change 2 * ⟪W+k • Y t,k • ((-gm M) • pull (X t))⟫ = 0 ↔ _
  rw [pull,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_left,real_inner_smul_left,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    mul_eq_zero,or_iff_right hk,mul_eq_zero,or_iff_right (neg_ne_zero.mpr hm),
    mul_eq_zero,or_iff_right (inv_ne_zero (pow_ne_zero 3 hp))]

lemma circle_iff :
    Circle X W ↔ (∀ t, ⟪Y t,X t⟫ = 0) ∧ ∀ t, ⟪W,X t⟫ = 0 := by
  rw [Circle,fix_norm (Z:=X) (fun t => (g.law.velocity t).norm_sq)]
  simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or,real_inner_comm (Y _) (X _)]

end Tidal.Passage

end ThreeBody.Space
