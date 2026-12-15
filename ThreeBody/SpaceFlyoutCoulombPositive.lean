module

public import ThreeBody.SpaceFlyoutCoulombChoose

/-! # A positive-energy motion always ejects at least one body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

open Ejection.Cycle (masses)
open Ejection (Ejected)


include j

lemma linear (he : 0 < e) :
    ∃ v > 0, ∀ᶠ t in atTop, v * t ≤ radiusAt M f t := by
  let a := √(2*e)
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos two_pos he)
  have ha2 : a^2 = 2*e := Real.sq_sqrt (mul_pos two_pos he).le
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (((eventually_ge_atTop (0:ℝ)).and j.expanding).and j.floor)
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (2*s)] with t ht h₂
  have hi : radiusAt M f s-a*s ≤ radiusAt M f t-a*t := by
    apply j.compare (p:=fun u => radiusAt M f u-a*u) (hs s le_rfl).1.1 ht
    · intro u hu
      exact (j.radius_rate (hs u hu.1).1.1).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)
    intro u hu _
    obtain ⟨⟨h₀,hp⟩,hf⟩ := hs u hu.1.le
    refine ⟨_,sub_nonneg.mpr ?_,(j.radius_rate h₀).sub ((hasDerivAt_id' u).const_mul a)⟩
    rw [mul_one,le_div_iff₀ (j.rad_pos h₀)]
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow,ha2,j.rad_sq h₀]
    exact sub_nonneg.mp ((j.identity h₀) ▸
      (mul_pos ((kappa_pos M).trans_le hf) (j.rad_pos h₀)).le)
  linarith only [j.rad_pos (hs s le_rfl).1.1,hi,mul_le_mul_of_nonneg_left h₂ ha.le]

lemma escape_of_scale (he : 0 < e) (hb : 0 < b)
    (hs : ∀ᶠ t in atTop, b * radiusAt M f t ≤ separation (f t)) : Ejected D f := by
  obtain ⟨a,ha,hl⟩ := j.linear he
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (0:ℝ)).and hl).and hs)
  refine ⟨T,b*a,mul_pos hb ha,fun t ht => j.here (hT t ht).1.1,fun t ht => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hT t ht).1.2 hb.le).trans (hT t ht).2

lemma loose (he : 0 < e) (hb : ¬ Tendsto (score M e f) atTop atTop) :
    Ejected D f := by
  obtain ⟨a,ha,hu⟩ := j.cycle.edge_floor (by rwa [cycle_score])
  obtain ⟨b,hb,hv⟩ := j.cycle.cycle.edge_floor (by rwa [cycle_score,cycle_score])
  rw [cycle_radius] at hu
  rw [cycle_radius,cycle_radius] at hv
  apply j.escape_of_scale he (lt_min ha hb)
  filter_upwards [eventually_ge_atTop (0:ℝ),hu,hv] with t ht h₁ h₂
  rw [split_sep,le_min_iff]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a b) (j.rad_pos ht).le).trans h₁,
    (mul_le_mul_of_nonneg_right (min_le_right a b) (j.rad_pos ht).le).trans h₂⟩

lemma tight (he : 0 < e) (h : Core M f) : Ejected D f := by
  apply j.escape_of_scale he (mul_pos (by norm_num : (0:ℝ)<3) (gap_pos M))
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hl
  rw [mul_assoc]
  exact (j.far_sep ht hl).le

theorem positive (he : 0 < e) :
    Ejected D f ∨ Ejected D (Ejection.Cycle.next f) ∨
      Ejected D (Ejection.Cycle.next (Ejection.Cycle.next f)) := by
  by_cases hf : Tendsto (score M e f) atTop atTop
  · exact (j.choose hf).imp (j.tight he) (Or.imp (j.cycle.tight he) (j.cycle.cycle.tight he))
  exact Or.inl (j.loose he hf)

end Forward

end Tidal.LongRange

end ThreeBody.Space
