module

public import ThreeBody.SpaceFlyoutRadialTide

/-! # An inner energy clock defined at all sufficiently late physical instants -/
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
def instant (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (e + outerMass M * (Detection.gravity M * outside M (f t) -
    ‖deriv (jacobi M f) t‖^2/2)) / innerMass M

/-- Replace the two exterior attractions by the central one. The
derivative of the resulting expression uses no inner velocity. -/
def central (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (e + outerMass M * (Detection.gravity M * ‖jacobi M f t‖⁻¹ -
    ‖deriv (jacobi M f) t‖^2/2)) / innerMass M

lemma energy_split (M : Masses) (P Z : Triple3) :
    M.energyOf P Z = innerMass M * specific M P Z +
      outerMass M * (‖Flyout.offset M Z‖^2/2 - Detection.gravity M * outside M P) := by
  have hl : innerMass M * gm M = M.G*M.m₂*M.m₃ := by
    have hm := add_pos M.h₂ M.h₃
    unfold innerMass gm
    field_simp
  rw [Masses.energyOf,Flyout.kinetic_identity,specific,outside,Detection.gravity]
  have hw := Flyout.weighted_identity M ‖P.2.1-P.1‖ ‖P.2.2-P.1‖
  have ha := congrArg (fun x => x/‖pair P‖) hl
  unfold Masses.binding
  simp only [div_eq_mul_inv,pair] at hw ha ⊢
  linarith only [hw,ha]

lemma instant_eq (H : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    instant M e f t = specific M (f t) (deriv f t) := by
  obtain ⟨he,hv,_⟩ := H.regular ho
  have hh : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
    (Flyout.offset_deriv M hv.hasDerivAt).deriv
  rw [instant,hh,div_eq_iff (inner_pos M).ne']
  rw [energy_split] at he
  linarith only [he]

lemma central_rate (H : Flight M e D f) (ht : t ∈ D) (ha : 0 < separation (f t))
    (hr : 0 < ‖jacobi M f t‖) :
    HasDerivAt (central M e f)
      (-(outerMass M * Detection.gravity M/innerMass M) *
        ⟪deriv (jacobi M f) t,residual M (f t)⟫) t := by
  have hx := (Ejection.spectator_diff (H.laws _ ht) ha).hasDerivAt
  have hv := Ejection.spectator_law H ht ha
  have hu := (((Scattering.potential_deriv hx hr).const_mul
    (Detection.gravity M)).sub (hv.norm_sq.div_const 2)).const_mul (outerMass M)
  convert! (hu.const_add e).div_const (innerMass M) using 1
  simp only [Ejection.force,force_split,Ejection.jacobi,real_inner_smul_right,
    inner_sub_right]
  simp only [real_inner_comm (pull _),real_inner_comm (residual _ _)]
  ring

lemma Leg.perturbation (g : Leg M f) :
    Tracks 3 (instant M g.e f) (central M g.e f) := by
  apply (g.monopole.const_mul (outerMass M * Detection.gravity M/innerMass M)).eq
  filter_upwards with t
  unfold instant central surplus Detection.outerRadius Ejection.jacobi
  ring

lemma Leg.central_limit (g : Leg M f) :
    ∃ a, Tracks 3 (instant M g.e f) (fun _ => a) := by
  obtain ⟨a,_,ha⟩ := integrate (n:=3) (by decide) (F:=central M g.e f)
    (G:=fun t => -(outerMass M * Detection.gravity M/innerMass M) *
      ⟪deriv (jacobi M f) t,residual M (f t)⟫)
    (g.late.mono (fun _ ht => central_rate g.law (g.inside ht) (g.separation_pos ht)
      (g.radius ht))) ((g.velocity.inner g.gradient).const_mul _)
  exact ⟨a,g.perturbation.trans ha⟩

end RadialPhase
end Tidal

end ThreeBody.Space
