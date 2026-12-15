module

public import ThreeBody.SpaceFlyoutCoulombDirection

/-! # The inverse sixth-power law at exceptional angles -/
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
def depth₆ (M : Masses) (a : ℝ) (W B d : E) :=
  ‖driftSpin M a W B d‖^2/(2*gm M)

lemma depth₆_pos (M : Masses) (B : E) (ha : 0 < a) (hw : 0 < ‖W‖) (hd : ‖d‖ = 1)
    (hn : ¬Average.Oblique W d) :
    0 < depth₆ M a W B d ↔ ¬Balanced M a W B d := by
  rw [depth₆,div_pos_iff_of_pos_right (mul_pos two_pos (gm_pos M)),sq_pos_iff,
    norm_ne_zero_iff,Ne,drift_zero M B ha hw hd hn]

lemma third_power (hs : Second M W 0 (coefficient M a W d) J
    (periodicSpin M a v θ W B d)) (hn : ¬Average.Oblique W d) :
    Tendsto (fun t => t^3 • J t) atTop (𝓝 (driftSpin M a W B d)) := by
  apply change_power (b:=epoch M W) 3 (epoch_top M W) (clock_ratio M W)
  obtain ⟨h₀,h₁⟩ := disappears M a hn
  have ht := hs.2.add_const (driftSpin M a W B d)
  simpa only [periodicSpin,h₀,h₁,smul_zero,zero_add,sub_zero,
    sub_add_cancel,smul_smul,←pow_succ'] using ht

structure Sixth (M : Masses) (f : ℝ → Triple3) (a : ℝ) (W B d : E) : Prop where
  offset : Offset M f W B
  spin : Tendsto (fun t => t^3 • BoundedPair.turn f t) atTop (𝓝 (driftSpin M a W B d))
  recurrent : (minima f).NeBot
  closest : Tendsto (fun t => t^6*lengthAt f t) (minima f) (𝓝 (depth₆ M a W B d))
  lower : liminf (fun t => t^6*lengthAt f t) atTop = depth₆ M a W B d
  positive : 0 < depth₆ M a W B d ↔ ¬Balanced M a W B d

theorem sixth (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < ℓ) (hd : ‖d‖ = 1) (hx : RadialPhase.Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) (hn : ¬Average.Oblique W d) :
    ∃! B, Sixth M f (gm M/ℓ^2) W B d := by
  obtain ⟨g,_⟩ := RadialPhase.make_clock H h hz
  obtain ⟨B,hB,hu⟩ := offset H.toFlight h (RadialPhase.repeat_line (gm_pos M) hl hx) hw hW
  have hs := third_power (radial_formula H.toFlight h hz hw hB hl hx) hn
  have ha := div_pos (gm_pos M) (pow_pos hl 2)
  exact ⟨B,⟨hB,hs,Average.late_minima g,Average.pericenter_limit g hs,Average.floor g hs,
    depth₆_pos M B ha hw hd hn⟩,fun B' h' => hu B' h'.offset⟩

theorem Sixth.avoids (h : Sixth M f a W B d) (hn : ¬Balanced M a W B d) :
    ∀ᶠ t in atTop, 0 < lengthAt f t := by
  have hp := h.positive.mpr hn
  rw [depth₆,div_pos_iff_of_pos_right (mul_pos two_pos (gm_pos M)),sq_pos_iff,
    norm_ne_zero_iff] at hp
  filter_upwards [h.spin.eventually (isOpen_ne.mem_nhds hp)] with t ht
  by_contra! hz
  have hh := BoundedPair.turn_zero (le_antisymm hz (norm_nonneg _))
  exact ht (by rw [hh,smul_zero])

end Tidal.LongRange

end ThreeBody.Space
