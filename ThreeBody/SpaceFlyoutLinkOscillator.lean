module

public import ThreeBody.SpaceFlyoutLinkPace

/-! # A nonsingular real vector oscillator for a bounded inner pair -/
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

lemma eccentricity (hs : 0 ≤ s) :
    HasDerivAt (lenz M f ∘ α) (reaction (gm M) (pair (f (α s)))
      (impulse f (α s)) (Bounds.field M (f (α s)))) s := by
  have hd : HasDerivAt (lenz M f) (response M f (α s)) (α s) := by
    rcases hs.eq_or_lt with h|h
    · exact RadialPhase.lenz_rate (g.physical (H.after hs))
        (by rw [←h,H.start];exact H.launch)
    · exact g.vector_deriv (by
        rw [H.beginAt]
        exact H.start.ge.trans_lt (H.increasing (mem_Ici.mpr le_rfl) hs h))
  convert! hd.scomp s (H.rate _ hs) using 1
  rw [response,reaction,reaction,impulse,real_inner_smul_left,real_inner_smul_right]
  module

lemma oscillator (hs : 0 ≤ s) :
    HasDerivAt (core M g.e f ∘ α)
      ((2*instant M g.e f (α s)) • impulse f (α s) +
       ripple (pair (f (α s))) (impulse f (α s)) (Bounds.field M (f (α s)))) s := by
  have hh := ((H.inner_energy hs).const_mul 2).smul (H.inner_position hs)
  have ha := (H.eccentricity hs).const_smul (gm M)
  convert! hh.sub ha using 1
  rw [Function.comp_apply,reaction,ripple]
  have hk := gm_pos M
  match_scalars <;> field_simp <;> ring

lemma dilation (hs : 0 ≤ s) :
    HasDerivAt (pairing f ∘ α)
      (gm M + (2*instant M g.e f (α s) + Detection.effect M f (α s)) *
        lengthAt f (α s)) s := by
  refine H.reference (ψ:=fun t => gm M +
    (2*instant M g.e f t + Detection.effect M f t) * lengthAt f t)
    (fun _ ht => g.pairing_cont ht) ?_ ?_ hs
  · intro t ht
    have hi : ContinuousAt (Detection.effect M f) t :=
      (pair_cont.continuousAt.comp (g.physical ht.le).cont).inner
        (BoundedPair.field_continuous (g.physical ht.le) (g.tail.apart ht.le))
    exact continuousAt_const.add (((continuousAt_const.mul (g.instant_cont ht.le)).add hi).mul
      (g.length_cont ht.le))
  · intro t ht ho
    refine ⟨_,g.pairing_rate ht ho,?_⟩
    have hp : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
    rw [smul_eq_mul]
    field_simp
    ring

end Ray

end Slow

end Shooting
end Tidal

end ThreeBody.Space
