module

public import ThreeBody.SpaceFlyoutCoulombDistance

/-! # The all-time lower envelope and the law at every late minimum -/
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
open Average (minima_top late_minima)
variable {k ψ : ℝ → ℝ}

lemma floor_from_minima {F G : ℝ → ℝ} (hm : (minima f).NeBot)
    (hF : Tendsto F (minima f) (𝓝 a)) (hG : Tendsto G atTop (𝓝 a))
    (hl : ∀ᶠ t in atTop, G t ≤ F t) :
    liminf F atTop = a := by
  have hb : IsBoundedUnder (· ≥ ·) atTop F := by
    apply isBoundedUnder_of_eventually_ge (a:=a-1)
    filter_upwards [hl,hG.eventually (lt_mem_nhds (by linarith : a-1 < a))] with t ht hg
    exact le_trans hg.le ht
  have hc := hF.isCoboundedUnder_ge
  have hq : IsCoboundedUnder (· ≥ ·) atTop F := by
    obtain ⟨b,hb⟩ := hc
    exact ⟨b,fun c he => hb c (he.filter_mono (map_mono minima_top))⟩
  apply le_antisymm
  · exact (liminf_le_liminf_of_le minima_top hb hc).trans_eq hF.liminf_eq
  exact hG.liminf_eq.symm.trans_le (liminf_le_liminf hl hG.isBoundedUnder_ge hq)

theorem envelope (g : Clock M f) (hs : Tendsto ψ atTop atTop)
    (hp : ∀ᶠ t in atTop, 0 ≤ k t)
    (hk : Tendsto (fun t => k t/(ψ t)^4) atTop (𝓝 0))
    (hc : Tendsto (fun t => (ψ t)^2 • BoundedPair.turn f t) atTop (𝓝 C))
    (hd : Tendsto (fun t => k t • ((ψ t)^2 • BoundedPair.turn f t-C)) atTop (𝓝 B)) :
    Tendsto (fun t => k t*((ψ t)^4 * lengthAt f t - ‖C‖^2/(2*gm M)))
      (minima f) (𝓝 (⟪B,C⟫/gm M)) ∧
    liminf (fun t => k t*((ψ t)^4 * lengthAt f t - ‖C‖^2/(2*gm M))) atTop =
      ⟪B,C⟫/gm M := by
  have hm := separation_correction g (hs.mono_left minima_top)
    (hk.mono_left minima_top) (hc.mono_left minima_top) (hd.mono_left minima_top)
  have hv := (spin_variation hc hd).div_const (2*gm M)
  rw [mul_div_mul_left _ _ two_ne_zero] at hv
  refine ⟨hm,floor_from_minima (late_minima g) hm hv ?_⟩
  filter_upwards [g.spin_floor,hp] with t ht ha
  rw [mul_div_assoc,sub_div]
  apply mul_le_mul_of_nonneg_left _ ha
  refine sub_le_sub ?_ le_rfl
  rw [div_le_iff₀ (mul_pos two_pos (gm_pos M)),mul_assoc,mul_comm (lengthAt f t)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Tidal.LongRange

end ThreeBody.Space
