module

public import ThreeBody.SpatialPassageFirst
public import ThreeBody.SpatialPassageSecond

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
/-- Parameters read once, and two elementary bounds valid on the whole future ray. -/
structure Profile (M:Masses) (f:ℝ→Triple3) (T a b c:ℝ) : Prop where
  binding : ∀ t≥T, -a ≤ specific M (f t) (deriv f t)
  turn : ∀ t≥T, ‖spin (f t) (deriv f t)‖ ≤ b
  bound : ∀ t≥T, BoundState (gm M) (pair (f t)) (pair (deriv f t))
  leaving : ∃ W:E,Tendsto (fun t=>Flyout.offset M (deriv f t)) atTop (𝓝 W) ∧ ‖W‖≤c

lemma certify (H:MaximalFlight M Q V D f)
    (hc:Comparison M f X Y W S)
    (ht:T∈D) {B:Bounds M} (hr:Reading B (f T) (deriv f T) a b)
    (he:∀ᶠ t in atTop,M.energyOf (f t) (deriv f t)≤e)
    (hs:Bands M e a b c l h) :
    Profile M f T a b c:=by
  have hu:=envelope H ht hr
  have hv:‖W‖≤c:=by
    apply (sq_le_sq₀ (norm_nonneg _) hs.positive).mp
    apply le_of_mul_le_mul_left _ (Flyout.outer_pos M)
    linarith only [total_cost hc he,hs.energy,mul_le_mul_of_nonneg_left
      (readings hc hu 0).1 (Flyout.inner_pos M).le]
  have z:=hr.check.future ht H
  have run (t:ℝ) (p:T≤t) :=hr.check.extend H ht (z.domain p) p
  refine ⟨fun t p=>hr.energy.trans (cost_of_transfer (run t p)).1,
    fun t p=>(cost_of_transfer (run t p)).2.trans hr.turn,?_,W,hc.speed,hv⟩
  intro t p
  have k:=z.energy t p
  have m:=B.cost_nonneg B.work_pos.le (f t)
  have w:=div_pos (gm_pos M) B.length
  refine ⟨gm_pos M,B.lower.trans (z.pair_bounds t p).1,?_⟩
  unfold specific at k
  rw [mul_div_assoc]
  linarith only [k,m,w]

def eccentricitySq (M:Masses) (P Z:Triple3):=
  eccS (gm M) (pair P) (pair Z)^2+eccC (gm M) (pair P) (pair Z)^2

theorem Profile.lower (g:Profile M f T a b c) (ht:T≤t):
    1-2*a*b^2/(gm M)^2 ≤ eccentricitySq M (f t) (deriv f t):=by
  have k:=g.bound t ht
  have w:=g.binding t ht
  have b₁:=g.turn t ht
  have m:=k.eccentricity
  rw [div_pow,mul_pow,k.sq] at m
  unfold specific at w
  unfold Tidal.spin at b₁
  have y:2*gm M/‖pair (f t)‖-‖pair (deriv f t)‖^2 ≤ 2*a:=by
    rw [mul_div_assoc];linarith only [w]
  have l:=mul_le_mul y (pow_le_pow_left₀ (norm_nonneg _) b₁ 2) (sq_nonneg _) (k.energy.le.trans y)
  unfold eccentricitySq
  linarith only [m,div_le_div_of_nonneg_right l (sq_nonneg (gm M))]

end Ephem
