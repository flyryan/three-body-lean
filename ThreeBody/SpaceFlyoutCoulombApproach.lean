module

public import ThreeBody.SpaceFlyoutCoulombVanish

/-! # The next spin coefficient at every approach to zero -/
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
open RadialPhase (Close repeat_line)
variable {l : Filter ℝ} {ν : ℝ}

lemma second_zero
    (hs : Second M W 0 C (BoundedPair.turn f) Z) (ht : l ≤ atTop)
    (hz : Tendsto Z l (𝓝 B)) :
    Tendsto (fun t => epoch M W t • ((epoch M W t)^2 • BoundedPair.turn f t-C))
      l (𝓝 B) := by
  simpa only [sub_zero,sub_add_cancel,zero_add] using (hs.2.mono_left ht).add hz

lemma first_corrected
    (hs : Second M W 0 C (BoundedPair.turn f) Z) :
    Tendsto (fun t => (epoch M W t)^2 • BoundedPair.turn f t) atTop (𝓝 C) := by
  apply change_power (b:=fun t => t) 2 tendsto_id (epoch_ratio M W)
  simpa only [sub_zero] using hs.first

structure Near (M : Masses) (f : ℝ → Triple3) (W C A : E) : Prop where
  first : Tendsto (fun t => (epoch M W t)^2 • BoundedPair.turn f t) atTop (𝓝 C)
  next : ∀ l : Filter ℝ, l ≤ atTop → Tendsto (lengthAt f) l (𝓝 0) →
    Tendsto (fun t => epoch M W t • ((epoch M W t)^2 • BoundedPair.turn f t-C)) l (𝓝 A)

lemma near (H : Flight M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) (hw : 0 < ‖W‖)
    (hB : Offset M f W B) (hl : 0 < ℓ) (hd : ‖d‖ = 1)
    (hx : Close (fun t => pair (f t)) (fun t => RadialPhase.radial (gm M) ℓ θ t • d)) :
    Near M f W (coefficient M (gm M/ℓ^2) W d) (driftSpin M (gm M/ℓ^2) W B d) := by
  have hs := radial_formula H h hz hw hB hl hx
  refine ⟨first_corrected hs,fun l ht hr => ?_⟩
  exact second_zero hs ht (spin_at_zero ht hr W B (div_pos (gm_pos M)
    (pow_pos hl 2)) hd hx)

def excess (M : Masses) (f : ℝ → Triple3) (W : E) (b t : ℝ) :=
  epoch M W t*((epoch M W t)^4*lengthAt f t-b)

/-- A lower comparison valid eventually on the full ray plus equality
in the limit on the filter of all local minima. -/
structure TightFloor (f : ℝ → Triple3) (g : ℝ → ℝ) (b : ℝ) : Prop where
  recurrent : (minima f).NeBot
  limit : Tendsto g (minima f) (𝓝 b)
  minorant : ∃ p : ℝ → ℝ, Tendsto p atTop (𝓝 b) ∧ ∀ᶠ t in atTop, p t ≤ g t

theorem TightFloor.lower {g : ℝ → ℝ} (h : TightFloor f g b) : liminf g atTop = b := by
  obtain ⟨p,hp,he⟩ := h.minorant
  exact floor_from_minima h.recurrent h.limit hp he

lemma inverse_cube (M : Masses) (W : E) :
    Tendsto (fun t => epoch M W t/(epoch M W t)^4) atTop (𝓝 0) := by
  have he := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (epoch_top M W))
  apply he.congr'
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  simp only [Function.comp_def]
  field_simp

lemma Near.minima_limit (h : Near M f W C A) (g : Clock M f) :
    Tendsto (excess M f W (‖C‖^2/(2*gm M))) (minima f) (𝓝 (⟪A,C⟫/gm M)) :=
  separation_correction g ((epoch_top M W).mono_left Average.minima_top)
    ((inverse_cube M W).mono_left Average.minima_top)
    (h.first.mono_left Average.minima_top)
    (h.next _ Average.minima_top (Average.length_limit g))

end Tidal.LongRange

end ThreeBody.Space
