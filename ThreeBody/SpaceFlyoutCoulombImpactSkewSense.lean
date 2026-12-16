module

public import ThreeBody.SpaceFlyoutCoulombImpactShapeGram

/-! # Only the roots of the third Legendre polynomial can hide a reversed heading -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
def Nodal (x d : E) := 5*⟪x,d⟫^2 = 3*‖x‖^2

lemma odd_injective (h : M.m₂ ≠ M.m₃) :
    octupole M x d=octupole M y w → oddPart x d=oddPart y w := by
  have ha : Flyout.left M ≠ Flyout.right M :=
    fun h' => h ((div_left_inj₀ (add_pos M.h₂ M.h₃).ne').mp h')
  exact mul_left_cancel₀ (mul_ne_zero (mul_pos M.grav M.h₁).ne' (sub_ne_zero.mpr ha))

lemma odd_factor (hx : 0 < ‖x‖) (d : E) :
    oddPart x d=((5*⟪x,d⟫^2-3*‖x‖^2)/(2*‖x‖^7))*⟪x,d⟫ := by
  rw [oddPart]
  field_simp

lemma Matches.projection_sq (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) :
    ⟪jacobi M f s,d⟫^2=⟪jacobi M f' t,w⟫^2 := by
  obtain ⟨hg,_,hh⟩ := h.fixed j k
  rw [tide_eq j.radius_pos j.unit,tide_eq k.radius_pos k.unit,←hg.nx] at hh
  have hc := mul_pos M.grav M.h₁
  have hp := j.radius_pos
  have he := sub_left_inj.mp (mul_left_cancel₀ (div_pos hc (pow_pos hp 3)).ne' hh)
  exact mul_left_cancel₀ (by norm_num : (3:ℝ)≠0)
    ((div_left_inj₀ (pow_ne_zero 2 hp.ne')).mp he)

lemma Eight.projection (h : Eight (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (hm : M.m₂ ≠ M.m₃) (hn : ¬Nodal (jacobi M f s) d) :
    ⟪jacobi M f s,d⟫=⟪jacobi M f' t,w⟫ := by
  have hh := odd_injective hm (h.fixed j k)
  have hp := j.radius_pos
  rw [odd_factor hp,odd_factor k.radius_pos,←(h.seven.fixed j k).1.nx,
    ←h.seven.projection_sq j k] at hh
  exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hn)
    (mul_ne_zero two_ne_zero (pow_ne_zero 7 hp.ne'))) hh

lemma Directed.off_node (h : Directed M f t d a) (j : Sight M e D f t d) :
    ¬Nodal (jacobi M f t) d := by
  have hc := h.aspect_eq j
  rw [aspect] at hc
  have hp := sq_pos_of_pos j.radius_pos
  have hz := (div_eq_iff hp.ne').mp (sub_eq_iff_eq_add.mp hc)
  intro he
  unfold Nodal at he
  linarith only [hz,he,hp]

end Impact

end Tidal.LongRange

end ThreeBody.Space
