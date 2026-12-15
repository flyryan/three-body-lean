module

public import ThreeBody.SpaceFlyoutRadialRay
public import ThreeBody.SpatialKeplerRecognition

/-! # Uniqueness of the periodic position comparison, with or without impacts -/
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
variable {X Y : ℝ → E}

/-- Agreement with a periodic curve to vanishing absolute error. Only positions
are used. The comparison is not assumed to obey any equation of motion. -/
structure Repeats (f : ℝ → Triple3) (X : ℝ → E) : Prop where
  continuous : Continuous X
  periodic : ∃ T : ℝ, 0 < T ∧ Function.Periodic X T
  agrees : Tendsto (fun t => pair (f t)-X t) atTop (𝓝 0)

theorem Repeats.unique (h : Repeats f X) (h' : Repeats f Y) : X = Y := by
  obtain ⟨_,ht,hp⟩ := h.periodic
  obtain ⟨_,hu,hq⟩ := h'.periodic
  apply Scattering.periodic_unique hp hq ht hu
  simpa only [sub_sub_sub_cancel_left,sub_zero] using h'.agrees.sub h.agrees

lemma Repeats.bounded (h : Repeats f X) : ∃ B, ∀ᶠ t in atTop, lengthAt f t ≤ B := by
  obtain ⟨_,ht,hp⟩ := h.periodic
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := (hp.compact_of_continuous ht.ne' h.continuous).exists_isMaxOn
    (range_nonempty _) continuous_norm.continuousOn
  have hh := h.agrees.norm
  rw [norm_zero] at hh
  refine ⟨‖X s‖+1,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with t ht
  have hu : ‖X t‖ ≤ ‖X s‖ := hs (mem_range_self t)
  change ‖pair (f t)‖ ≤ ‖X s‖+1
  linarith only [hu,ht,norm_le_norm_sub_add (pair (f t)) (X t)]

lemma Repeats.outcome (h : Repeats f X) (hl : Linear M D f) : Outcome D f := by
  obtain ⟨_,hb⟩ := h.bounded
  exact hl.escape hb

lemma repeat_ellipse {Y : ℝ → E} (h : Scattering.Asymptote M f X Y) :
    Repeats f X := by
  obtain ⟨⟨T,hT⟩,hx⟩ := h
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (hT.velocity t).continuousAt),
    ⟨T,hT.duration,fun t => (hT.cycle t).1⟩,hx⟩

lemma repeat_line {θ : ℝ} (hk : 0 < k) (hl : 0 < l)
    (h : Close (fun t => pair (f t)) (fun t => radial k l θ t • x)) :
    Repeats f (fun t => radial k l θ t • x) :=
  ⟨(radial_cont _ _ _).smul continuous_const,
    ⟨2*π/(l^3/k),by positivity,fun t => by dsimp only; rw [radial_periodic _ hk hl t]⟩,h.limit⟩

/-- All energy signs. Linear escape with a bounded pair is equivalent to
a nonzero limiting outer ray and asymptotic periodicity of the inner position.
There is one matching periodic curve, even with no advance choice of period. -/
theorem periodic_iff (H : MaximalFlight M Q V D f) :
    Outcome D f ↔ Linear M D f ∧ ∃! X, Repeats f X := by
  constructor
  · intro h
    have h' := Ejection.journey H
    refine ⟨linear_of_outcome h' h,?_⟩
    by_cases hc : Detection.Hyperbolic M D f
    · obtain ⟨_,_,X,Y,hx⟩ := (Scattering.kepler_iff H).mp hc
      have hi := repeat_ellipse hx
      exact ⟨X,hi,fun _ hh => hh.unique hi⟩
    obtain ⟨_,_,_,_,_,_,_,hl,_,_,_,_,_,_,hx,_⟩ := spatial h' h hc
    have hi := repeat_line (gm_pos M) hl hx
    exact ⟨_,hi,fun _ hh => hh.unique hi⟩
  rintro ⟨hl,X,hx,_⟩
  exact hx.outcome hl

end RadialPhase
end Tidal

end ThreeBody.Space
