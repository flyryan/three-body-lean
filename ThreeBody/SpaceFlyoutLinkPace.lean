module

public import ThreeBody.SpaceFlyoutLinkPatch

/-! # Regularized position and momentum equations with no separation denominators -/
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

namespace Ray
variable (H : Ray g α)
include H

lemma inner_position (hs : 0 ≤ s) :
    HasDerivAt (fun u => pair (f (α u))) (impulse f (α s)) s := by
  refine H.reference (φ := fun t => pair (f t)) (ψ:=impulse f)
    (fun _ ht => pair_cont.continuousAt.comp (g.physical ht.le).cont)
    (fun _ ht => impulse_cont g ht) ?_ hs
  intro t ht ho
  exact ⟨_,pair_deriv ((g.physical ht).regular ho).2.1.hasDerivAt,rfl⟩

lemma inner_energy (hs : 0 ≤ s) :
    HasDerivAt (instant M g.e f ∘ α)
      ⟪impulse f (α s),Bounds.field M (f (α s))⟫ s := by
  refine H.reference (ψ:=fun t => ⟪impulse f t,Bounds.field M (f t)⟫)
    (fun _ ht => g.instant_cont ht.le) (fun _ ht => (impulse_cont g ht).inner
      (BoundedPair.field_continuous (g.physical ht.le) (g.tail.apart ht.le))) ?_ hs
  intro t ht ho
  refine ⟨_,energy_rate g.law (g.inside ht) ho,?_⟩
  rw [impulse,real_inner_smul_left,smul_eq_mul]

lemma velocity (hs : 0 ≤ s) :
    HasDerivAt (impulse f ∘ α)
      (core M g.e f (α s) + lengthAt f (α s)^2 • Bounds.field M (f (α s))) s := by
  refine H.reference (ψ:=fun t => core M g.e f t + lengthAt f t^2 • Bounds.field M (f t))
    (fun _ ht => impulse_cont g ht) (fun _ ht => (core_cont g ht).add
      (((g.length_cont ht.le).pow 2).smul
        (BoundedPair.field_continuous (g.physical ht.le) (g.tail.apart ht.le)))) ?_ hs
  intro t ht ho
  obtain ⟨_,_,hv⟩ := (g.physical ht).regular ho
  have h := (BoundedPair.length_rate (g.physical ht) ho).smul (pair_deriv hv)
  refine ⟨_,h,?_⟩
  rw [core,RadialPhase.instant_eq (g.physical ht) ho,RadialPhase.lenz_regular M ho,
    Bounds.relative,vector,specific,Early.outward,pull]
  have hp : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hk := gm_pos M
  unfold lengthAt innerRadius
  match_scalars <;> field_simp; ring

end Ray

end Slow

end Shooting
end Tidal

end ThreeBody.Space
