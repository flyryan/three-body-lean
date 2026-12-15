module

public import ThreeBody.SpaceFlyoutPeriExchange

/-! # One-sided rational neighborhoods with a chosen absolute separation scale -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
/-- Choose one side of the accumulation point and allow a small error in
the launch. Every parameter in this window is collision-free. -/
structure Window (g : Curve φ) (d k : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/256
  close : |(g.tuned-k)-2*d| ≤ d/64

namespace Window
variable {g : Curve φ} (wd : Window g d k)
include wd

lemma span : 127/64*d ≤ g.tuned-k ∧ g.tuned-k ≤ 129/64*d := by
  constructor <;> linarith only [(abs_le.mp wd.close).1,(abs_le.mp wd.close).2]

lemma below : k < g.tuned := by linarith only [wd.pos,wd.span.1]

lemma permitted : |k| ≤ 1/100 := by
  have hg := g.chosen (Classical.choice (g.pull g.result.1))
  obtain ⟨hu,hv⟩ := abs_le.mp hg.tiny_k
  rw [abs_le]
  constructor <;> linarith only [hu,hv,wd.below,wd.span.2,wd.small]

theorem floor (F : Sweep (φ k) k) (ht : 0 ≤ t) :
    24/25*d^2 < lengthAt F.f t := by
  apply lt_of_lt_of_le _ (g.always F ht)
  rw [g.below wd.below.le]
  have hd := wd.pos
  linarith only [pow_le_pow_left₀ (by positivity) wd.span.1 2,sq_pos_of_pos hd]

theorem ceiling (F : Sweep (φ k) k) (n : ℕ) (hn : 30720 ≤ d*((n:ℝ)+1)^2) :
    lengthAt F.f (F.date n) < 26/25*d^2 := by
  have hm : g.contact n - g.tuned ≤ d/256 := by
    apply (g.residual_radius n).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn]
  have he : g.contact n-k ≤ 517/256*d := by linarith only [hm,wd.span.2]
  have hu := pow_le_pow_left₀ (sub_pos.mpr (wd.below.trans (g.above n))).le he 2
  apply lt_of_le_of_lt ((g.catalog F).depths n).2
  rw [show (k-g.contact n)^2 = (g.contact n-k)^2 by ring]
  linarith only [hu,sq_pos_of_pos wd.pos]

theorem limit (F : Sweep (φ k) k) :
    24/25*d^2 < liminf (lengthAt F.f) atTop ∧
      liminf (lengthAt F.f) atTop < 26/25*d^2 := by
  have hd := wd.pos
  obtain ⟨_,_,hl,hu⟩ := (g.catalog F).late
  rw [show (k-g.tuned)^2 = (g.tuned-k)^2 by ring] at hl hu
  exact ⟨by linarith only [hl,pow_le_pow_left₀ (by positivity) wd.span.1 2,sq_pos_of_pos hd],
    by linarith only [hu,pow_le_pow_left₀ (sub_pos.mpr wd.below).le wd.span.2 2,sq_pos_of_pos hd]⟩

end Window

end Tidal.Shooting.Depth

end ThreeBody.Space
