module

public import ThreeBody.SpaceFlyoutRadialAxis

/-! # Cartesian asymptotics for every bounded binary escaping with zero limiting spin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
lemma Frequency.unit {A : E} (g : Frequency M f) (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0))
    (ha : Tendsto (lenz M f) atTop (𝓝 A)) : ‖A‖ = 1 := by
  have ht := (((g.energy.limit (by decide)).const_mul 2).mul
    (hz.norm.pow 2)).div_const (gm M ^ 2)
  have he := ht.const_add 1
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,add_zero] at he
  have hh : ‖A‖^2 = 1 :=
    tendsto_nhds_unique (ha.norm.pow 2) (he.congr' (g.late.mono fun _ hx =>
      (g.vector_energy hx).symm))
  nlinarith only [norm_nonneg A,hh]

namespace Clock
variable (g : Clock M f)

include g in
lemma ray_decay : Decay 2 (fun t => pair (f t) + lengthAt f t • lenz M f t) := by
  apply (((g.pairs.mul (g.spin_zero g.zero).norm).const_mul (gm M)⁻¹)).dom
  filter_upwards [g.late] with t ht
  rw [g.vector_dist ht,←div_eq_inv_mul]
  exact le_abs_self _

include g in
lemma ray_tracking {A : E} (ha : Tracks 2 (lenz M f) (fun _ => A)) :
    Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • (-A)) := by
  apply (g.ray_decay.sub (g.distances.smul ha)).eq
  filter_upwards with t
  rw [smul_sub,smul_neg]
  abel

include g in
theorem direction : ∃ d : E, ‖d‖ = 1 ∧ Tracks 2 (lenz M f) (fun _ => -d) ∧
    Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d) := by
  obtain ⟨A,hA,ha⟩ := g.vector_limit
  exact ⟨-A,by rw [norm_neg,g.unit g.zero hA],by simpa only [neg_neg] using ha,
    g.ray_tracking ha⟩

end Clock

lemma Close.attach {p q : ℝ → ℝ} {F : ℝ → E} {d : E}
    (h : Close p q) (hd : ‖d‖ = 1) (hh : Tracks 2 F (fun t => p t • d)) :
    Close F (fun t => q t • d) := by
  have h₂ : Decay 2 (fun t => ‖F t-p t • d‖) := Decay.norm hh
  have hw := (h₂.mul (h₂.mul h₂)).weaken (i:=4) (by decide)
  apply ((hw.add h).const_mul 4).dom
  filter_upwards with t
  have ht : ‖F t - q t • d‖ ≤ ‖F t - p t • d‖ + ‖p t-q t‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (p t • d) _).trans
    rw [←sub_smul,norm_smul,hd,mul_one]
  have hm := pow_le_pow_left₀ (norm_nonneg _) ht 3
  have hs := mul_nonneg (sq_nonneg (‖F t-p t • d‖-‖p t-q t‖))
    (add_nonneg (norm_nonneg (F t-p t • d)) (norm_nonneg (p t-q t)))
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  apply le_trans _ (le_abs_self _)
  linarith only [hm,hs]

/-- Fixed direction and fixed epoch in the original physical coordinates
relative to B. The estimate concerns positions, not singular velocities. -/
theorem spatial (H : Ejection.Journey M e D f) (i : Outcome D f)
    (hs : ¬ Detection.Hyperbolic M D f) :
    ∃ (l θ : ℝ) (W d : E) (p : ℝ → ℝ) (T C : ℝ), 0 < l ∧ 0 < ‖W‖ ∧ ‖d‖ = 1 ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      innerMass M*l^2 = outerMass M*‖W‖^2 - 2*e ∧
      Tracks 2 (lenz M f) (fun _ => -d) ∧
      Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d) ∧
      Close (fun t => pair (f t)) (fun t => radial (gm M) l θ t • d) ∧
      Schedule f (gm M/l^2) (l^3/gm M) θ p T C := by
  obtain ⟨g,W,_,_,hW,hw,h⟩ := make_clock H i ((i.singular_iff H).mp hs).1
  obtain ⟨d,hd,hu,hr⟩ := g.direction
  obtain ⟨T,C,hc⟩ := g.schedule
  exact ⟨g.root,g.angle,W,d,g.phase,T,C,g.positive,hw,hd,hW,h,hu,hr,g.estimate.attach hd hr,hc⟩

end RadialPhase
end Tidal

end ThreeBody.Space
