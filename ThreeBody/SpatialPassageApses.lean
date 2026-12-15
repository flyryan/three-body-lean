module

public import ThreeBody.SpatialPassageTransfer

/-! # Two speed comparisons on the limiting Kepler ellipse -/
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
variable {X Y : ℝ → E} (g : Comparison M f X Y W T)
include g

lemma turning_rate (t : ℝ) :
    HasDerivAt (fun s => ⟪X s,Y s⟫) (‖Y t‖^2-gm M/‖X t‖) t := by
  have hh := (g.law.velocity t).inner ℝ (g.law.force t)
  rw [pull,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hh
  convert! hh using 1
  have hp := g.law.clear t
  field_simp
  ring

lemma turning (he : IsLocalExtr (fun s => ‖X s‖^2) t) :
    ‖moment (X t) (Y t)‖ = ‖X t‖*‖Y t‖ ∧
    (‖Y t‖^2 - gm M/‖X t‖ ≠ 0 →
    ∀ᶠ s in 𝓝[≠] t, 0 < (‖Y t‖^2-gm M/‖X t‖)*(‖X s‖^2-‖X t‖^2)) := by
  have hd (u : ℝ) : HasDerivAt (fun s => ‖X s‖^2) (2*⟪X u,Y u⟫) u :=
    (g.law.velocity u).norm_sq
  have hz := (mul_eq_zero.mp ((hd t).deriv.symm.trans he.deriv_eq_zero)).resolve_left two_ne_zero
  refine ⟨?_,fun hn => RadialPhase.turn_test (turning_rate g t) hz hn
    (Eventually.of_forall fun s => ⟨2,two_pos,hd s⟩)⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [moment_norm,hz,mul_pow]
  ring

/-- Compare the speeds at minimum and maximum separation of a periodic
Kepler binary. Circles are allowed in both weak inequalities. -/
theorem apses :
    (∃ t, ‖moment (X t) (Y t)‖ = ‖X t‖*‖Y t‖ ∧ gm M/‖X t‖ ≤ ‖Y t‖^2) ∧
    (∃ t, ‖moment (X t) (Y t)‖ = ‖X t‖*‖Y t‖ ∧ ‖Y t‖^2 ≤ gm M/‖X t‖) := by
  let R := fun t => ‖X t‖^2
  have hp : Function.Periodic R T := fun u => by dsimp only [R];rw [(g.law.cycle u).1]
  have hc : Continuous R :=
    (continuous_iff_continuousAt.mpr (fun t => (g.law.velocity t).continuousAt)).norm.pow 2
  have hm := hp.compact_of_continuous g.law.duration.ne' hc
  constructor
  · obtain ⟨t₀,⟨t,rfl⟩,hs⟩ := hm.exists_isMinOn (range_nonempty _) continuousOn_id
    have he : IsLocalMin R t := Eventually.of_forall fun s => hs (mem_range_self s)
    obtain ⟨ha,hb⟩ := turning g (.inl he)
    refine ⟨t,ha,?_⟩
    by_contra! hn
    obtain ⟨s,hu⟩ := (hb (sub_neg.mpr hn).ne).exists
    exact hu.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hn).le
      (sub_nonneg.mpr (hs (mem_range_self s))))
  obtain ⟨t₀,⟨t,rfl⟩,hs⟩ := hm.exists_isMaxOn (range_nonempty _) continuousOn_id
  have he : IsLocalMax R t := Eventually.of_forall fun s => hs (mem_range_self s)
  obtain ⟨ha,hb⟩ := turning g (.inr he)
  refine ⟨t,ha,?_⟩
  by_contra! hn
  obtain ⟨s,hu⟩ := (hb (sub_pos.mpr hn).ne').exists
  exact hu.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hn).le
    (sub_nonpos.mpr (hs (mem_range_self s))))

end Tidal.Passage

end ThreeBody.Space
