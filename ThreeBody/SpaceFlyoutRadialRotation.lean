module

public import ThreeBody.SpaceFlyoutRadialMean

/-! # A fixed limiting phase on a singular binary tail -/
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
open Complex (I)

namespace Frequency
variable (g : Frequency M f)

lemma eccentric_bound : Decay 0 g.eccentric := by
  have hc : Decay 0 (fun t => (g.cosine t : ℂ)) :=
    g.cosine_bound.dom (Eventually.of_forall fun _ => (Complex.norm_real _).le)
  have hs : Decay 0 (fun t => (g.sine t : ℂ)*I) := by
    apply g.sine_bound.dom
    filter_upwards with t
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  exact hc.add hs

lemma change_bound : Decay 3 g.change := by
  apply (g.defect_bound.mul (((fixed (1:ℂ)).sub g.eccentric_bound).norm)).dom
  filter_upwards with t
  rw [change,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    rotation_norm,mul_one,Complex.norm_real,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]

/-- Convergence of the complex mean element includes rectilinear orbits and
circular orbits. In the circular case the limit may vanish. -/
lemma average_limit : ∃ z : ℂ, Tendsto g.average atTop (𝓝 z) ∧
    Tracks 2 g.average (fun _ => z) :=
  integrate (n:=2) (by decide) ((eventually_gt_atTop g.T).mono fun _ ht =>
    g.average_rate ht) g.change_bound

lemma eccentric_norm (t : ℝ) :
    ‖g.average t‖^2 = g.cosine t^2 + g.sine t^2 := by
  rw [average,norm_mul,rotation_norm,mul_one,←Complex.normSq_eq_norm_sq]
  have he : g.eccentric t = (⟨g.cosine t,g.sine t⟩ : ℂ) :=
    Complex.re_add_im (⟨g.cosine t,g.sine t⟩ : ℂ)
  rw [he,Complex.normSq_mk,sq,sq]

lemma norm_identity (ht : g.T ≤ t) :
    ‖g.average t‖^2 - 1 = (g.root^2 / (gm M)^2) *
      (2*lengthAt f t^2*(instant M g.e f t - (-(g.root^2)/2)) -
        ‖BoundedPair.turn f t‖^2) := by
  rw [eccentric_norm,cosine,sine]
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hr|hr
  · rw [BoundedPair.turn_zero hr.symm,pairing_zero hr.symm,←hr,norm_zero]
    ring
  rw [instant_eq (g.physical ht) (Ejection.outside_regular (g.separation_pos ht) hr),
    specific,BoundedPair.turn,spin,moment_norm,pairing]
  have he : ‖pair (f t)‖ = lengthAt f t := rfl
  have hk := gm_pos M
  rw [he]
  field_simp
  ring

lemma norm_tracking (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) :
    Tracks 3 (fun t => ‖g.average t‖^2) (fun _ => 1) := by
  have h := (g.spin_zero hz).norm
  have hd : Decay 3 (fun t => instant M g.e f t - (-(g.root^2)/2)) := g.energy
  have hc := ((g.distances.mul g.distances).const_mul 2).mul hd
  apply ((hc.sub ((h.mul h).weaken (i:=3) (by decide))).const_mul
    (g.root^2 / (gm M)^2)).eq
  filter_upwards [g.late] with t ht
  rw [g.norm_identity ht,sq (lengthAt f t),sq ‖BoundedPair.turn f t‖]

theorem phase_limit (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) :
    ∃ θ : ℝ, Tracks 2 g.average (fun _ => Complex.exp ((θ:ℂ)*I)) := by
  obtain ⟨z,hz',ht⟩ := g.average_limit
  have he : ‖z‖^2 = 1 :=
    tendsto_nhds_unique (hz'.norm.pow 2) ((g.norm_tracking hz).limit (by decide))
  have ho : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hw := Complex.norm_mul_exp_arg_mul_I z
  rw [ho,Complex.ofReal_one,one_mul] at hw
  exact ⟨z.arg,by rwa [hw]⟩

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
