module

public import ThreeBody.SpaceFlyoutShootTorque

/-! # No binary collision at any finite forward time -/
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

namespace Chosen

variable (g : Chosen p k D f)
include g

/-- During the escape the pair spin has a strict sign for every
finite time, even though its limit is zero. -/
theorem negative (ht : 0 ≤ t) : signed f t < 0 := by
  have hi : Tendsto (signed f) atTop (𝓝 0) :=
    ((proj_cont 2).tendsto (0:E)).comp g.limit
  apply strict_side (B:=fun t => drive (f t)) (fun _ hu => g.signed_rate hu)
    hi (fun _ hu => g.adverse hu) ht
  have he : ∀ᶠ u in 𝓝[>] t, Sundman.ordinary (f u) :=
    (g.physical ht).isolated.filter_mono (nhdsGT_le_nhdsNE t)
  obtain ⟨u,hu,ho⟩ := ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and he).exists
  have hr : 0 < lengthAt f u := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  refine ⟨u,hu,fun h => g.aimed (ht.trans hu.le) hr ?_⟩
  rw [h,abs_zero,mul_zero]
  exact hr.le

lemma initial_sign : k < 0 := by
  have h := g.negative le_rfl
  rwa [signed,BoundedPair.turn,g.run.position,g.run.velocity.deriv,initial_turn] at h

lemma lower : -(1/50000) ≤ k := (abs_le.mp g.small_initial).1

lemma positive (ht : 0 ≤ t) : 0 < lengthAt f t := by
  refine lt_of_le_of_ne (norm_nonneg (pair (f t))) ?_
  intro hz
  have h := g.negative ht
  rw [signed,BoundedPair.turn_zero hz.symm] at h
  exact (lt_irrefl (0:ℝ)) h

theorem never (ht : 0 ≤ t) : Sundman.ordinary (f t) :=
  Ejection.outside_regular (g.tail.apart ht) (g.positive ht)

lemma newton (ht : 0 ≤ t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (mass.accel (f t)) t :=
  ⟨((g.physical ht).regular (g.never ht)).2.1.hasDerivAt,
    ((g.physical ht).regular (g.never ht)).2.2⟩

lemma growth (ht : 0 ≤ t) : 500 + 9/10*p*t ≤ ‖jacobi mass f t‖ := by
  have h := g.tail.grows t ht
  rw [initial_radius g.run,sub_zero] at h
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (pace_le g.fast) ht) 500).trans h

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
