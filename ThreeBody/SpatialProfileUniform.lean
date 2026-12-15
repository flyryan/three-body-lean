module

public import ThreeBody.SpatialProfileNormalize

/-! # An observation law with no restriction on either rate of approach -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

/-- Joint convergence as launch velocity tends to the tuned one and
physical time tends to infinity. The relative sizes may oscillate. -/
theorem uniform_window (g : Laws H c) (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun j => residual (quadratic H) (c*P^2) (u j-H.tuned) (v j)
      (low (G j).f (v j))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨x,_,ms,hms,hx⟩ := isCompact_Icc.tendsto_subseq (x := fun n =>
    bias (u (ns n)-H.tuned) (v (ns n))) (fun n => bias_range _ _)
  let p := ns ∘ ms
  have hp : Tendsto p atTop atTop := hns.comp hms.tendsto_atTop
  let w := fun j => weight (u (p j)-H.tuned) (v (p j))
  have ht := (hv.comp hp).eventually (eventually_gt_atTop 0)
  have hy : Tendsto (fun j => w j/(v (p j))^2) atTop (𝓝 (1-|x|)) := by
    refine (hx.abs.const_sub 1).congr' ?_
    filter_upwards [ht] with j h
    exact (time_part _ h).symm
  have hw := window F hf g (hu.comp hp) (fun j => G (p j)) (hv.comp hp)
    (w:=w) (x:=x) hx hy
  have hl := ((hx.sub ((hx.abs.const_sub 1).const_mul (c*P^2))).pow 2).const_mul (quadratic H)
  have hh := hw.sub hl
  rw [sub_self] at hh
  refine ⟨ms,hh.congr' ?_⟩
  filter_upwards [ht] with j h
  exact (normalize _ _ _ _ _ h).symm

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
