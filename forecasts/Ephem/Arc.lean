module

public import Ephem.Profile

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
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

theorem extend (g:MaximalFlight M Q V D f) (ht:T∈D)
    (b:B.Check (f T) (deriv f T)) (ha:T≤t): B.Arc f T t :=
  b.extend g ht (b.forever ht g ha) ha

lemma zone (a:B.Arc f T t) : B.Zone (f t):= a.zone t (right_mem_Icc.mpr a.time)

lemma motion (a:B.Arc f T t) :
    HasDerivAt (innerPos f) (innerVel f t) t ∧
    HasDerivAt (innerVel f) (external M f t - gm M • pull (innerPos f t)) t :=by
  rw [show external M f t - gm M • pull (innerPos f t) = pair (M.accel (f t))
    from (Bounds.relative _ _).symm]
  exact ⟨pair_deriv (a.velocity t (right_mem_Icc.mpr a.time)),
    pair_deriv (a.force t (right_mem_Icc.mpr a.time))⟩

lemma negative (a:B.Arc f T t): specific M (f t) (deriv f t) ≤ -(gm M/B.L):=by
  linarith only [a.bound,B.cost_nonneg B.work_pos.le (f t)]

lemma state (a:B.Arc f T t): BoundState (gm M) (innerPos f t) (innerVel f t):=by
  have m:=negative a
  unfold specific at m
  refine ⟨gm_pos M,B.lower.trans a.inside.1,?_⟩
  rw [mul_div_assoc]
  linarith only [m,div_pos (gm_pos M) B.length]

lemma e_id (a:B.Arc f T t) :
    energyRoot M f t^2= -2*specific M (f t) (deriv f t):=by
  rw [energyRoot, (state a).sq,specific, mul_div_assoc]
  ring

lemma root_floor (a:B.Arc f T t) : 2*gm M/B.L ≤ energyRoot M f t^2:=by
  rw [e_id a,mul_div_assoc]
  linarith only [negative a]

lemma gap_monotone (a:B.Arc f T t) : B.gap (f T) ≤ B.gap (f t) :=
  (le_add_of_nonneg_right (mul_nonneg B.pace.le (sub_nonneg.mpr a.time))).trans a.growth

lemma decrement {i : ℕ} (hi:0 < i) (a:B.Arc f T t) (hu:0≤U) :
    ∃ d,HasDerivAt (fun r=>U/B.gap (f r)^i) d t ∧
      (i:ℝ)*B.v*U/B.gap (f t)^(i+1) ≤ -d:=by
  have h:=zone a
  have hv:=B.gap_rate h (a.velocity t (right_mem_Icc.mpr a.time))
  have x:(0:ℝ) < i:=by exact_mod_cast hi
  have e:=inverse_deriv hi h.outer (i*U)
  rw [mul_div_cancel_left₀ _ x.ne'] at e
  have hh:=e.comp t hv
  refine ⟨_,hh,?_⟩
  rw [neg_mul,neg_neg,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg h.outer.le _)
  linarith only [mul_le_mul_of_nonneg_left a.rapid.le (mul_nonneg x.le hu)]

lemma outer_drift (a:B.Arc f T t):
    ‖Flyout.offset M (deriv f t)-Flyout.offset M (deriv f T)‖ ≤
      (M.G*M.total/B.v)/B.gap (f T):=by
  have hu:=div_pos (mul_pos M.grav M.total_pos) B.pace
  have v:=B.pace
  have h:=displacement (m:=fun s=>Flyout.offset M (deriv f s))
    (g₀:=fun s=>(M.G*M.total/B.v)/B.gap (f s)) a.time (by
      intro s hs
      obtain ⟨d,h₁,h₂⟩:=decrement (i:=1) (by norm_num) (a.restrict hs) hu.le
      norm_num only [Nat.cast_one,one_mul,pow_one,Nat.reduceAdd] at h₁ h₂
      rw [mul_div_cancel₀ _ v.ne'] at h₂
      exact ⟨_,_,Flyout.offset_deriv M (a.force s hs),h₁,(a.zone s hs).force.trans h₂⟩)
  exact h.trans (sub_le_self _ (div_nonneg hu.le (zone a).outer.le))

end Ephem
