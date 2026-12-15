module

public import ThreeBody.SpatialShearPole

/-! # A displacement estimate on any finite interval of the escape -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

variable {g : Leg M f}

lemma budget {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {X : ℝ → W} {n : ℕ} (ha : 0 ≤ a) (hn : 0 < n) (ht : g.T ≤ t)
    (hd : 0 < d) (hc : d ≤ clearance M g.L f g.T)
    (hm : ∀ u ∈ Icc g.T t, ∃ w, HasDerivAt X w u ∧
      ‖w‖ ≤ a/clearance M g.L f u^(n+1)) :
    ‖X t-X g.T‖ ≤ a/((n:ℝ)*g.v*d^n) := by
  have hv := g.tail.pace
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let p := clearance M g.L f
  let q := radialSpeed M f
  let y := fun s => a/((n:ℝ)*g.v*p s^n)
  have hy : 0 ≤ y t := div_nonneg ha
    (mul_nonneg (mul_pos hn' hv).le (pow_nonneg (g.tail.positive ht).le _))
  refine le_trans ?_ ((sub_le_self (y g.T) hy).trans
    (div_le_div_of_nonneg_left ha (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hc n) (mul_pos hn' hv).le)))
  apply displacement (m:=X) (g₀:=y) ht
  intro u hu
  have hp : 0 < p u := g.tail.positive hu.1
  obtain ⟨w,hw,hh⟩ := hm u hu
  have hr : HasDerivAt p (q u) u := g.tail.clear_rate g.law hu.1
  refine ⟨w,-(a*q u/(g.v*p u^(n+1))),hw,?_,?_⟩
  · convert! (hasDerivAt_const u a).div (((hr).pow n).const_mul ((n:ℝ)*g.v))
      (by dsimp; positivity) using 1
    rw [zero_mul,zero_sub,pow_succ,Pi.pow_apply]
    have he : p u^(n-1)*p u = p u^n := by rw [←pow_succ,Nat.sub_add_cancel hn]
    field_simp
    linear_combination a * q u * he
  rw [neg_neg]
  refine hh.trans ?_
  change a / p u^(n+1) ≤ _
  field_simp
  exact mul_le_mul_of_nonneg_left (g.tail.speed _ hu.1).le ha

end Tidal.Shear

end ThreeBody.Space
