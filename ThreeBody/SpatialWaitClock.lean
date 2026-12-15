module

public import ThreeBody.SpatialWaitHorizon

/-! # Compare physical time at a common regularized parameter -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {p q : ℝ} {F : Sweep p k} {G : Sweep q l}

lemma radius_control (K : Sweep.Matched F G b δ) (hs : 0 ≤ s) :
    |F.radius s-G.radius s| ≤ runway b s * δ := by
  have hf := K.joint.speed
  have hp := K.joint.pos
  have h := (K.near hs).radius.rise
  rw [Real.norm_eq_abs,one_mul] at h
  have hw := mul_nonneg ((show (0:ℝ) ≤ 480 by norm_num).trans (runway_floor hf hs)) hp.le
  unfold Slow.scale at h
  change |F.radius s-G.radius s| ≤ _ at h
  linarith only [h,hw]

lemma regular_difference {f g : ℝ → ℝ} {d : ℝ} (hs : 0 ≤ s)
    (hf : ∀ x ≥ 0, HasDerivAt f (F.radius x) x)
    (hg : ∀ x ≥ 0, HasDerivAt g (G.radius x) x)
    (he : f 0 = g 0) (h : ∀ x ∈ Icc 0 s, F.radius x-G.radius x ≤ d) :
    f s-g s ≤ d*s := by
  have hu := Burrau.increase (p₀:=fun x => d*x-(f x-g x)) hs (by
    intro x hx
    exact ⟨_,((hasDerivAt_id' x).const_mul d).sub ((hf x hx.1).sub (hg x hx.1)),
      by linarith only [h x hx]⟩)
  linarith only [hu,he]

lemma monotone_runway (hb : 1 ≤ b) (ht : t ≤ s) : runway b t ≤ runway b s :=
  add_le_add_right (mul_le_mul_of_nonneg_left ht (by linarith)) _

lemma clocks (K : Sweep.Matched F G b δ) (hs : 0 ≤ s) :
    |F.α s-G.α s| ≤ runway b s*δ*s := by
  have h : ∀ x ∈ Icc 0 s, |F.radius x-G.radius x| ≤ runway b s*δ :=
    fun x hx => (radius_control K hx.1).trans (mul_le_mul_of_nonneg_right
      (monotone_runway K.joint.speed hx.2) K.joint.pos.le)
  have he := F.ray.start.trans G.ray.start.symm
  rw [abs_le]
  constructor
  · have hu := regular_difference (F:=G) (G:=F) (d:=runway b s*δ) hs G.ray.rate F.ray.rate
      he.symm (fun x hx => by linarith only [(abs_le.mp (h x hx)).1])
    linarith only [hu]
  exact regular_difference (F:=F) (G:=G) hs F.ray.rate G.ray.rate he
    (fun x hx => (abs_le.mp (h x hx)).2)

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
