module

public import ThreeBody.SpaceFlyoutShootDirections

/-! # Prescribing energy while adjusting the initial transverse velocity -/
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

lemma launch_cost : 1/501 ≤ external := by
  have hy : 0 < ‖initial.2.1-initial.1‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ordinary).1
  have hu : ‖initial.2.1-initial.1‖ ≤ 501 := by
    apply (norm_sub_le _ _).trans
    simp only [initial,norm_smul,Real.norm_eq_abs,base_norm,axis_norm]
    norm_num
  exact le_trans (one_div_le_one_div_of_le hy hu) (le_add_of_nonneg_right (by positivity))

/-- The cutoff away from the shooting interval is used only to make
the speed an everywhere continuous real function bounded below by one. -/
def adjust (e k : ℝ) := max 1 (√(3*(e+1+external-k^2/4)))

lemma adjust_cont (e : ℝ) : Continuous (adjust e) := by unfold adjust; fun_prop

lemma adjust_energy (he : -(2/3) ≤ e) (hk : |k| < 1/100) :
    mass.energyOf initial (velocity (adjust e k) k) = e := by
  have hh : 1 ≤ 3*(e+1+external-k^2/4) := by
    nlinarith only [he,launch_cost,sq_lt_sq' (abs_lt.mp hk).1 (abs_lt.mp hk).2]
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_one] at hs
  rw [energy,adjust,max_eq_right hs,Real.sq_sqrt (zero_le_one.trans hh)]
  ring

theorem tuned (he : -(2/3) ≤ e) :
    ∃ p k D f, Chosen p k D f ∧ mass.energyOf initial (velocity p k) = e := by
  obtain ⟨k,D,f,g⟩ := select (adjust_cont e) (fun _ => le_max_left _ _)
  exact ⟨_,_,_,_,g,adjust_energy he g.small⟩

theorem fixed_speed (hp : 1 ≤ p) : ∃ k D f, Chosen p k D f :=
  select (speed:=fun _ => p) continuous_const (fun _ => hp)

theorem unit_speed :
    ∃ k D f, Chosen 1 k D f ∧ mass.energyOf initial (velocity 1 k) < -(2/3) := by
  obtain ⟨k,D,f,g⟩ := fixed_speed le_rfl
  refine ⟨_,_,_,g,?_⟩
  rw [energy]
  nlinarith only [launch_cost,sq_lt_sq' (abs_lt.mp g.small).1 (abs_lt.mp g.small).2]

/-- A single fixed negative energy, an explicit launch family, no
binary collision at a finite future time, and infinitely many strict
local minima with values tending to zero. -/
theorem half :
    ∃ (p k : ℝ) (D : Set ℝ) (f : ℝ → Triple3),
      -(1/50000) ≤ k ∧ k < 0 ∧ 1 ≤ p ∧
      mass.energyOf initial (velocity p k) = -(1/2) ∧
      MaximalFlight mass initial (velocity p k) D f ∧
      (∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) ∧
        HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t ∧
        500 + 9/10*p*t ≤ ‖jacobi mass f t‖ ∧ 0 < lengthAt f t ∧ lengthAt f t < 2 ∧
        signed f t < 0) ∧
      Tendsto (BoundedPair.turn f) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, ∃ t > s, RadialPhase.Low (lengthAt f) t ∧
        0 < lengthAt f t ∧ lengthAt f t*t^4 ≤ C) ∧
      ∃ W d, Oblique p f W d := by
  obtain ⟨p,k,D,f,g,he⟩ := tuned (e:=-(1/2)) (by norm_num)
  obtain ⟨_,_,W,d,_,T,C,_,hc,_,_,_,hp⟩ := g.asymptote
  refine ⟨p,k,D,f,g.lower,g.initial_sign,g.fast,he,g.run,
    fun t ht => ⟨g.future ht,g.never ht,(g.newton ht).1,(g.newton ht).2,
      g.growth ht,g.positive ht,g.tail.short t ht,g.negative ht⟩,
    g.limit,⟨C,hp.constant,?_⟩,W,d,hc⟩
  intro s
  obtain ⟨t,ht,hm⟩ := hp.later (b:=max T s)
  have hu := (le_max_left _ _).trans ht.le
  have hh := hp.lower t hu hm
  exact ⟨t,(le_max_right _ _).trans_lt ht,hh.1,g.positive (hp.start.le.trans hu),hh.2.1⟩

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
