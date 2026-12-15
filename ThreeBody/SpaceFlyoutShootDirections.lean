module

public import ThreeBody.SpaceFlyoutShootNever

/-! # Oblique asymptotes with a quantitative separation from both exceptional angles -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

/-- Suitable input for a test of the leading tidal coefficient. The
limiting direction d is oriented toward the far end of the limiting
radial orbit, so that the eccentricity vector tends to -d. -/
structure Oblique (p : ℝ) (f : ℝ → Triple3) (W d : E) : Prop where
  unit : ‖d‖ = 1
  speed : 0 < ‖W‖
  outer : Tendsto (deriv (jacobi mass f)) atTop (𝓝 W)
  inner : Tendsto (lenz mass f) atTop (𝓝 (-d))
  along : 2/5*p < ⟪d,W⟫
  across : 3/5*p < moment d W 2

lemma oblique_limits {W d : E} (hp : 1 ≤ p) (hu : ‖d‖ = 1) (hw : 0 < ‖W‖)
    (ho : Tendsto (deriv (jacobi mass f)) atTop (𝓝 W))
    (hi : Tendsto (lenz mass f) atTop (𝓝 (-d)))
    (hd : ∀ t ≥ 0, ‖lenz mass f t + base‖ ≤ 1/1000)
    (hv : ∀ t ≥ 0, ‖deriv (jacobi mass f) t - p • axis‖ ≤ 1/32) : Oblique p f W d := by
  have hx : ‖d - (1:ℝ) • base‖ ≤ 1/8 := by
    have h := le_of_tendsto ((hi.add_const base).norm)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hd _ ht)
    rw [one_smul,←norm_neg,neg_sub,sub_eq_neg_add]
    exact h.trans (by norm_num)
  have hy : ‖W - p • axis‖ ≤ p/32 := by
    have h := le_of_tendsto ((ho.sub_const (p • axis)).norm)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => hv _ ht)
    exact h.trans (by linarith only [hp])
  obtain ⟨ha,hb⟩ := oblique one_pos (zero_lt_one.trans_le hp) hx hy
  exact ⟨hu,hw,ho,hi,by simpa using ha,by simpa using hb⟩

namespace Chosen
variable (g : Chosen p k D f)
include g

theorem visits : BoundedPair.SmallVisits f := g.tail.quartic g.run.flight g.limit

theorem no_floor : ¬ Detection.Hyperbolic mass D f :=
  (g.outcome.singular_iff (Ejection.journey g.run)).mpr ⟨g.limit,g.visits⟩

theorem directions {W d : E} (hu : ‖d‖ = 1) (hw : 0 < ‖W‖)
    (ho : Tendsto (deriv (jacobi mass f)) atTop (𝓝 W))
    (hi : Tendsto (lenz mass f) atTop (𝓝 (-d))) : Oblique p f W d :=
  oblique_limits g.fast hu hw ho hi (fun _ ht => g.steady ht)
    (fun _ ht => (g.course ht).trans (by norm_num))

theorem asymptote :
    ∃ (l θ : ℝ) (W d : E) (phase : ℝ → ℝ) (T C : ℝ), 0 < l ∧
      Oblique p f W d ∧
      Tracks 2 (lenz mass f) (fun _ => -d) ∧
      Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d) ∧
      RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial 2 l θ t • d) ∧
      RadialPhase.Schedule f (2/l^2) (l^3/2) θ phase T C := by
  obtain ⟨l,θ,W,d,phase,T,C,hl,hw,hd,ho,_,hi,hx,he,hp⟩ :=
    RadialPhase.spatial (Ejection.journey g.run) g.outcome g.no_floor
  rw [show gm mass = 2 by norm_num [gm,mass]] at he hp
  exact ⟨l,θ,W,d,phase,T,C,hl,g.directions hd hw ho (hi.limit (by decide)),hi,hx,he,hp⟩

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
