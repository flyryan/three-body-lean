module

public import ThreeBody.SpaceFlyoutLinkInverse

/-! # Scaled relative velocity, specific energy and the eccentricity vector -/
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
namespace Slow

open RadialPhase (instant)
variable {g : Leg M f}

def impulse (f : ℝ → Triple3) (t : ℝ) := lengthAt f t • pair (deriv f t)
def core (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (2*instant M e f t) • pair (f t) - gm M • lenz M f t

def ripple (x y w : E) := ⟪x,y⟫ • w + ⟪x,w⟫ • y

lemma energy_rate (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (instant M e f) ⟪pair (deriv f t),Bounds.field M (f t)⟫ t := by
  have ha := H.laws t ht
  obtain ⟨_,hf,hv⟩ := ha.regular ho
  have hr : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hu := radial_rate (u:=fun s => pair (f s)) hr (pair_deriv hf.hasDerivAt)
  have hp := pair_deriv hv
  rw [Bounds.relative] at hp
  have h : HasDerivAt (fun s => specific M (f s) (deriv f s))
      ⟪pair (deriv f t),Bounds.field M (f t)⟫ t := by
    convert! (hp.norm_sq.div_const 2).sub ((hasDerivAt_const t (gm M)).div hu hr.ne') using 1
    rw [inner_sub_right,pull,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (pair (f t)) (pair (deriv f t))]
    field_simp
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.isOpen.mem_nhds ht,Sundman.ordinary_near ha.cont ho] with u hu ho'
  exact RadialPhase.instant_eq (H.laws u hu) ho'

lemma impulse_cont (g : Leg M f) (ht : g.T < t) : ContinuousAt (impulse f) t := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · let K := BoundedPair.allowance M g.e g.L (RadialPhase.gap g g.T)
    have he : impulse f t = 0 := by rw [impulse,←hz,zero_smul]
    rw [ContinuousAt,he]
    refine squeeze_zero_norm' (a:=fun u => √(lengthAt f u*K)) ?_ ?_
    · filter_upwards [lt_mem_nhds ht] with u hu
      apply Real.le_sqrt_of_sq_le
      rw [impulse,norm_smul_of_nonneg (show 0 ≤ lengthAt f u from norm_nonneg _),
        mul_pow,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (g.pair_rate hu.le) (norm_nonneg _)
    simpa only [Pi.mul_apply,←hz,zero_mul,Real.sqrt_zero] using
      ((g.length_cont ht.le).mul (continuousAt_const (y:=K))).sqrt.tendsto
  · have ho := Ejection.outside_regular (g.tail.apart ht.le) hz
    exact (g.length_cont ht.le).smul
      (pair_cont.continuousAt.comp ((g.physical ht.le).regular ho).2.2.continuousAt)

lemma core_cont (g : Leg M f) (ht : g.T < t) :
    ContinuousAt (core M g.e f) t :=
  ((continuousAt_const.mul (g.instant_cont ht.le)).smul
    (pair_cont.continuousAt.comp (g.physical ht.le).cont)).sub
      ((g.lenz_cont ht).const_smul (gm M))

end Slow

end Shooting
end Tidal

end ThreeBody.Space
