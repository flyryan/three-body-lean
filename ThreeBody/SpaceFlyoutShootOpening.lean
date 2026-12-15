module

public import ThreeBody.SpaceFlyoutShootData

/-! # Uniform escape across a continuum of release speeds -/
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

def external := 1/‖initial.2.1-initial.1‖ + 1/‖initial.2.2-initial.1‖

lemma external_nonneg : 0 ≤ external := by unfold external; positivity

lemma energy (p k : ℝ) :
    mass.energyOf initial (velocity p k) = p^2/3 + k^2/4 - 1 - external := by
  rw [Masses.energyOf,Flyout.kinetic_identity,velocity_offset,velocity_pair,
    norm_smul,norm_smul,normal_norm,axis_norm,Real.norm_eq_abs,Real.norm_eq_abs]
  have he : ‖initial.2.2-initial.2.1‖ = 1 := by
    change ‖pair initial‖ = _
    rw [initial_pair,base_norm]
  unfold Masses.binding external
  rw [he]
  norm_num [innerMass,outerMass,mass,Masses.total]
  ring

lemma energy_lt (p : ℝ) (hk : |k| < 1/10) :
    mass.energyOf initial (velocity p k) < p^2/3 - 99/100 := by
  rw [energy]
  nlinarith only [external_nonneg,sq_lt_sq' (abs_lt.mp hk).1 (abs_lt.mp hk).2]

lemma gravity : Detection.gravity mass = 3 := by
  norm_num [Detection.gravity,mass,Masses.total]

lemma weight : outerMass mass = 2/3 := by norm_num [outerMass,mass,Masses.total]

lemma initial_pass (H : MaximalFlight mass initial (velocity p k) D f)
    (hp : 1 ≤ p) (hk : |k| < 1/10) :
    Opening mass (mass.energyOf initial (velocity p k)) 2 f 0 := by
  have hi : clearance mass 2 f 0 = 498 := by rw [clearance,initial_radius H]; norm_num
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · rw [innerRadius,H.position,initial_pair,base_norm]
    norm_num
  · rw [hi]; norm_num
  · rw [initial_speed H]; linarith
  · rw [gravity,hi,initial_speed H]; nlinarith
  · rw [weight,Ejection.reserve,gravity,hi,initial_speed H]
    have hb : BoundedPair.binding mass = 1 := by norm_num [BoundedPair.binding,mass]
    rw [hb]
    linarith only [energy_lt p hk]

def pace (p : ℝ) := √(p^2-6/498)

lemma pace_sq (hp : 1 ≤ p) : pace p ^ 2 = p^2-6/498 := Real.sq_sqrt (by nlinarith)

lemma pace_le (hp : 1 ≤ p) : 9/10*p ≤ pace p := by
  unfold pace
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma pace_min (hp : 1 ≤ p) : 9/10 ≤ pace p := by linarith only [hp,pace_le hp]

lemma opens (H : MaximalFlight mass initial (velocity p k) D f)
    (hp : 1 ≤ p) (hk : |k| < 1/10) :
    Tail mass (mass.energyOf initial (velocity p k)) 2 D f 0 (pace p) := by
  obtain ⟨u,hu,ht⟩ := (initial_pass H hp hk).departure (Ejection.journey H) H.flight.origin
  rw [Ejection.reserve,gravity,clearance,initial_radius H,initial_speed H] at hu
  have he : pace p = u := by
    apply (sq_eq_sq₀ (by unfold pace; positivity) ht.pace.le).mp
    rw [hu,pace_sq hp]; norm_num
  rwa [he]

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
