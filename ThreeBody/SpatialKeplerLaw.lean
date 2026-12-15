module

public import ThreeBody.SpatialKeplerOrbit

/-! # Kepler’s inverse-square law and exact period -/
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

/-- A periodic solution of the two-body equation in relative coordinates. -/
structure Binary (k : ℝ) (X Y : ℝ → E) (T : ℝ) : Prop where
  duration : 0 < T
  cycle : ∀ t, X (t+T) = X t ∧ Y (t+T) = Y t
  clear : ∀ t, 0 < ‖X t‖
  velocity : ∀ t, HasDerivAt X (Y t) t
  force : ∀ t, HasDerivAt Y ((-k) • pull (X t)) t

namespace Ellipse
variable (l : Ellipse)

lemma attract (hk : 0 < k) (ha : 0 < a) (t : ℝ) :
    HasDerivAt (l.velocity k a) ((-k) • pull (l.position k a t)) t := by
  have hp := l.positive (l.angle (a^3/k) t)
  convert! ((l.tangent_rate _).scomp t (l.angle_rate (a^3/k) t)).const_smul a
    using 1
  rw [pull,l.radius hk ha,position]
  simp only [smul_smul]
  congr 1
  field_simp

lemma periodic (hk : 0 < k) (ha : 0 < a) (t : ℝ) :
    l.position k a (t+2*π/(a^3/k)) = l.position k a t ∧
    l.velocity k a (t+2*π/(a^3/k)) = l.velocity k a t := by
  have hn : 0 < a^3/k := by positivity
  obtain ⟨hF,hH,hp,hq⟩ := l.cycle (l.angle (a^3/k) t)
  simp only [position,velocity,tangent,shape,factor,angle_cycle l hn,
    hF,hH,hp,hq,and_self]

theorem binary (hk : 0 < k) (ha : 0 < a) :
    Binary k (l.position k a) (l.velocity k a) (2*π/(a^3/k)) :=
  ⟨by positivity,l.periodic hk ha,l.clear hk ha,l.move hk ha,l.attract hk ha⟩

end Ellipse

end Tidal.Scattering

end ThreeBody.Space
