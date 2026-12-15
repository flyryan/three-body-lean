module

public import ThreeBody.SpatialKeplerLaw
public import ThreeBody.SpatialKeplerAlignment

/-! # The error in the angle at the same physical time -/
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

variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {F G R₁ R₂ : ℝ → W₀} {θ ω ε : ℝ → ℝ} {A₀ B₀ : W₀}

lemma Tracks.sin (h : Tracks n θ ω) :
    Tracks n (fun t => Real.sin (θ t)) (fun t => Real.sin (ω t)) := by
  refine h.error.dom (Eventually.of_forall fun t => ?_)
  simpa only [Real.norm_eq_abs] using Real.abs_sin_sub_sin_le (θ t) (ω t)

lemma Tracks.cos (h : Tracks n θ ω) :
    Tracks n (fun t => Real.cos (θ t)) (fun t => Real.cos (ω t)) := by
  refine h.error.dom (Eventually.of_forall fun t => ?_)
  simpa only [Real.norm_eq_abs] using Real.abs_cos_sub_cos_le (θ t) (ω t)

lemma Tracks.scale (h : Tracks n θ ω) (A : W₀) :
    Tracks n (fun t => θ t • A) (fun t => ω t • A) := by
  have he : Decay n (fun t => (θ t - ω t) • A) := by
    simpa only [Nat.add_zero] using h.error.smul (fixed A)
  exact he.eq (Eventually.of_forall fun _ => sub_smul _ _ _)

lemma Tracks.turn (h : Tracks n θ ω) (A B : W₀) :
    Tracks n (fun t => Scattering.turn A B (θ t)) (fun t => Scattering.turn A B (ω t)) :=
  (h.cos.scale A).add (h.sin.scale B)

lemma Tracks.side (h : Tracks n θ ω) (A B : W₀) :
    Tracks n (fun t => Scattering.side A B (θ t)) (fun t => Scattering.side A B (ω t)) := by
  simp only [turn_side]
  exact h.turn _ _

variable {l : Ellipse} {K : ℝ}

lemma Aligned.phase (h : Aligned M f K l) :
    Tracks 2 (anomaly M f K) (l.angle (K^3/gm M)) := by
  refine (h.scalar.original.1.error.div_const l.lower).dom
    (Eventually.of_forall fun t => ?_)
  have he := l.inverse_bound (anomaly M f K t) (l.angle (K^3/gm M) t)
  have hx : l.mean (anomaly M f K t) - l.mean (l.angle (K^3/gm M) t) =
      firstLift M f t - turn l.p l.q (anomaly M f K t) := by
    rw [Ellipse.angle,l.solved,Ellipse.mean,Ellipse.rise]
    unfold anomaly
    ring
  rw [hx] at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos l.floor_pos]
  exact he

lemma Aligned.project (h : Aligned M f K l) :
    let a := l.angle (K^3/gm M)
    Tracks 2 (firstAxis M f) (fun t => l.F (a t)) ∧
    Tracks 2 (secondAxis M f) (fun t => l.H (a t)) ∧
    Tracks 2 (firstLift M f) (fun t => l.rise (a t)) ∧
    Tracks 2 (secondLift M f) (fun t => l.fall (a t)) :=
  ⟨h.spatial.original.1.trans (h.phase.turn _ _),
   h.spatial.original.2.trans (h.phase.side _ _),
   h.scalar.original.1.trans (h.phase.turn _ _),
   h.scalar.original.2.trans (h.phase.side _ _)⟩

end Tidal.Scattering

end ThreeBody.Space
