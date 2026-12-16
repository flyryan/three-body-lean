module

public import ThreeBody.SpatialPrefixIntervals

/-! # With equal partners the scaled mass product increases with spectator strength -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

lemma order_mix (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hu : i.w=0) (hv : j.w=0) (hh : i.h ≤ j.h) : i.r ≤ j.r := by
  by_contra! hr
  have hi' := hi.possible
  have hj' := hj.possible
  have ha := hi'.gravity
  have hb := hj'.gravity
  rw [hu,zero_pow (by decide : 2≠0),zero_add] at ha
  rw [hv,zero_pow (by decide : 2≠0),zero_add] at hb
  have hd : j.g-j.h < i.g-i.h := by
    have hm := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
      (mul_lt_mul_of_pos_left hr (by norm_num : (0:ℝ)<4))
    apply lt_of_not_ge
    intro he
    have he' := pow_le_pow_left₀ (sub_nonneg.mpr hi'.apart.le) he 2
    linarith only [he',hm,ha,hb]
  have hl : j.g*i.h < i.g*j.h := by
    have le := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hi'.apart.le)
    linarith only [le,mul_lt_mul_of_pos_right hd hi'.single]
  have he : j.g*i.h*j.r=i.g*j.h*i.r := by
    have hij := hi'.balance
    rw [hi.eight.size.symm.trans hj.eight.size,hi.eight.cusp.symm.trans hj.eight.cusp] at hij
    apply mul_left_cancel₀ hj'.size.ne'
    linear_combination i.h*hj'.balance - j.h*hij
  exact (mul_lt_mul_of_pos_right hl hj'.mix).not_ge
    ((mul_le_mul_of_nonneg_left hr.le
      (mul_pos (hi'.single.trans hi'.apart) hj'.single).le).trans_eq he.symm)

lemma same_strength (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hu : i.w=0) (hv : j.w=0) (hh : i.h=j.h) : i.g=j.g := by
  have hr := le_antisymm (order_mix hi hj hu hv hh.le) (order_mix hj hi hv hu hh.ge)
  have he := hi.possible.balance
  rw [hi.eight.size.symm.trans hj.eight.size,hi.eight.cusp.symm.trans hj.eight.cusp,
    hh,hr,←hj.possible.balance] at he
  exact mul_left_cancel₀ hj.possible.size.ne' (mul_right_cancel₀ hj.possible.mix.ne' he)

lemma low_equal (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hz : i.z=0) (hz' : j.z=0) : i.h+5*i.a^3/36=j.h+5*j.a^3/36 := by
  have h : i.c10=j.c10 := hi.eight.quadratic.symm.trans hj.eight.quadratic
  rw [Data.c10,Data.c10,hi.eight.cusp.symm.trans hj.eight.cusp] at h
  have he := mul_left_cancel₀ hj.possible.cusp.ne' h
  rw [second,second,hz,hz'] at he
  linear_combination -35/4 * he

def flat14 (i : Data) :=
  -1213*i.a^5/252252+2*i.a^2*i.h/637+81*i.h*i.r/2002

lemma high_equal (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hz : i.z=0) (hz' : j.z=0) (hu : i.w=0) (hv : j.w=0) : flat14 i=flat14 j := by
  have h : i.c14=j.c14 := hi.eight.quartic.symm.trans hj.eight.quartic
  rw [Data.c14,Data.c14,hi.eight.cusp.symm.trans hj.eight.cusp] at h
  have he := mul_left_cancel₀ hj.possible.cusp.ne' h
  rw [second,second,third,third,fourth,fourth,hz,hz',hu,hv] at he
  unfold flat14
  linear_combination he

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
