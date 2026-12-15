module

public import ThreeBody.SpaceFlyoutShootTarget

/-! # An oblique family with signed and adjustable initial pair spin -/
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

def mass : Masses := ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩

def base : E := !₂[1,0,0]
def normal : E := !₂[0,1,0]
def axis : E := !₂[3/5,4/5,0]

def initial : Triple3 := ((500:ℝ) • axis, (-(1/2):ℝ) • base, (1/2:ℝ) • base)
def velocity (p k : ℝ) : Triple3 := (p • axis, (-(k/2)) • normal, (k/2) • normal)

lemma base_norm : ‖base‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,base]

lemma normal_norm : ‖normal‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,normal]

lemma axis_norm : ‖axis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [norm3,axis]

lemma initial_pair : pair initial = base := by
  rw [pair,initial,←sub_smul]
  norm_num

lemma velocity_pair (p k : ℝ) : pair (velocity p k) = k • normal := by
  rw [pair,velocity,←sub_smul,show k/2 - -(k/2) = k by ring]

lemma initial_offset : Flyout.offset mass initial = (500:ℝ) • axis := by
  rw [Flyout.offset,initial_pair,initial]
  norm_num [Flyout.right,mass]

lemma velocity_offset (p k : ℝ) : Flyout.offset mass (velocity p k) = p • axis := by
  rw [Flyout.offset,velocity_pair,velocity]
  norm_num [Flyout.right,mass]
  module

lemma ordinary : Sundman.ordinary initial := by
  rw [ordinary_edges]
  have ha (x y : E) (i : Fin 3) (h : x i ≠ y i) : x - y ≠ 0 :=
    fun he => h (congrArg (fun z : E => z i) (sub_eq_zero.mp he))
  refine ⟨ha _ _ 1 ?_,ha _ _ 0 ?_,ha _ _ 1 ?_⟩ <;> norm_num [initial,axis,base]

lemma flat : planar initial := by
  unfold planar Ejection.Frame.send initial
  ext i <;> fin_cases i <;> norm_num [mirror,axis,base]

lemma flat_velocity (p k : ℝ) : planar (velocity p k) := by
  unfold planar Ejection.Frame.send velocity
  ext i <;> fin_cases i <;> simp [mirror,axis,normal]

lemma initial_turn (p k : ℝ) : spin initial (velocity p k) 2 = k := by
  rw [spin,initial_pair,velocity_pair]
  simp [moment,base,normal]

lemma offset_norm : ‖Flyout.offset mass initial‖ = 500 := by
  rw [initial_offset,norm_smul,axis_norm]
  norm_num

lemma initial_radius (H : MaximalFlight mass initial (velocity p k) D f) :
    rho mass f 0 = 500 := by rw [rho,H.position,offset_norm]

lemma initial_speed (H : MaximalFlight mass initial (velocity p k) D f) :
    radialSpeed mass f 0 = p := by
  have hh : deriv (jacobi mass f) 0 = Flyout.offset mass (velocity p k) :=
    (Flyout.offset_deriv mass H.velocity).deriv
  rw [radialSpeed,hh,jacobi,H.position,Early.outward,offset_norm,initial_offset,
    velocity_offset,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm]
  ring

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
