module

public import ThreeBody.SpatialMagicDecrease

/-! # Uniqueness of the parameter for the radial family -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

lemma square_formula (hr : 1<r) : square r=(4*r^2+r+1)/(r*(r^2+r+4)) := by
  have hp := (main hr).pos
  rw [square,split]
  field_simp
  ring

lemma radical (hr : 1<r) : √((1-split r)/3)=√(height r)*(r+1)*multiplier r := by
  have h := main hr
  have hp := h.pos
  have hv := h.left
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by linarith only [h.split_lt]),mul_pow,mul_pow,
    Real.sq_sqrt (height_pos hr).le,h.root,square_formula hr,split,height]
  field_simp
  ring

lemma correction (hr : 1<r) :
    1-square r+split r*(r-1)/2=(1-square r)*width r := by
  have hp := (main hr).pos
  have hh := sub_pos.mpr hr
  rw [width,square_formula hr,split]
  field_simp
  ring

lemma movement (hr : 1<r) :
    1-square r*multiplier r=(1-square r)*multiplier r*barrier (multiplier r) := by
  have hp := (main hr).left
  rw [←(main hr).root,barrier]
  field_simp
  ring

lemma crossing (hr : 1<r) (hz : test r=0) :
    147/2*√(height r)*width r=303/7*barrier (multiplier r) := by
  have h := main hr
  have hp := h.pos
  have hv := h.left
  have hu : 0 < 1-square r := by
    rw [←h.root]
    exact sub_pos.mpr (pow_lt_one₀ hv.le h.small (by decide))
  rw [test,correction hr,radical hr,movement hr] at hz
  apply mul_left_cancel₀ (show (r+1)*multiplier r*(1-square r) ≠ 0 by positivity)
  linear_combination hz

lemma no_second (ha : 1<a) (hb : a<b) (h₁ : test a=0) (h₂ : test b=0) : False := by
  have h := barrier_lt ha hb
  have ht := Real.sqrt_lt_sqrt (height_pos (ha.trans hb)).le (height_lt ha hb)
  have hp := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht (by norm_num : (0:ℝ)<147/2))
    (width_pos (ha.trans hb))
  have hu := mul_lt_mul_of_pos_left (width_lt ha hb)
    (mul_pos (by norm_num : (0:ℝ)<147/2) (Real.sqrt_pos.mpr (height_pos ha)))
  linarith only [hp,hu,crossing ha h₁,crossing (ha.trans hb) h₂,h]

theorem unique : ∃! r : ℝ, 1<r ∧ test r=0 := by
  obtain ⟨r,hr,h⟩ := root
  have hp := (show 1 < lo by norm_num [lo]).trans hr.1
  refine ⟨r,⟨hp,h⟩,?_⟩
  rintro y ⟨hy,hz⟩
  rcases lt_trichotomy r y with ha|ha|ha
  · exact (no_second hp ha h hz).elim
  · exact ha.symm
  exact (no_second hy ha hz h).elim

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
