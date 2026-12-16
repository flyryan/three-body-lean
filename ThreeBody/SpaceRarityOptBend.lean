module

public import ThreeBody.SpaceRarityOptSlopes

/-! # One supporting plane for each polynomial with a strict quadratic penalty -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}
open Rarity.Hull

lemma strong {i j l : ℝ} (hi : i+400000*fScale<0)
    (hj : 0<j+11000*fScale) (hk : j-11000*fScale<0) (hl : l+220*fScale<0)
    (x y : ℝ) : i*x^2+j*x*y+l*y^2 ≤ -fScale*(100000*x^2+100*y^2) := by
  have hp := fScale_pos.le
  have a := mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg x)
  have b := mul_nonpos_of_nonpos_of_nonneg hl.le (sq_nonneg y)
  have c := mul_nonneg hp (sq_nonneg x)
  have e := mul_nonneg hp (sq_nonneg y)
  rcases le_total 0 (x*y) with h|h
  · have m := mul_nonpos_of_nonpos_of_nonneg hk.le h
    have p := mul_nonneg hp (sq_nonneg (50*x-y))
    linarith only [a,b,c,e,m,p]
  · have m := mul_nonpos_of_nonneg_of_nonpos hj.le h
    have p := mul_nonneg hp (sq_nonneg (50*x+y))
    linarith only [a,b,c,e,m,p]

lemma weak {i j l : ℝ} (hi : 2*i+gScale<0)
    (hj : 0<2*j+gScale) (hk : 2*j-gScale<0) (hl : 5*l+gScale<0)
    (x y : ℝ) : i*x^2+j*x*y+l*y^2 ≤ 0 := by
  have hp := gScale_pos.le
  have a := mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg x)
  have b := mul_nonpos_of_nonpos_of_nonneg hl.le (sq_nonneg y)
  have c := mul_nonneg hp (sq_nonneg y)
  rcases le_total 0 (x*y) with h|h
  · have m := mul_nonpos_of_nonpos_of_nonneg hk.le h
    have p := mul_nonneg hp (sq_nonneg (2*x-y))
    linarith only [a,b,c,m,p]
  · have m := mul_nonpos_of_nonneg_of_nonpos hj.le h
    have p := mul_nonneg hp (sq_nonneg (2*x+y))
    linarith only [a,b,c,m,p]

def linear (a : Jet ℝ) (x y : ℝ) : ℝ := a.dx*x+a.dy*y

lemma eqn_bend (hr : r∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (h : Hot t d) (k : Hot u v) :
    firstForm r u v-firstForm r t d ≤ linear (Jet.real r w t d eqn) (u-t) (v-d)
      - fScale*(100000*(u-t)^2+100*(v-d)^2) := by
  obtain ⟨i,j,l,hi,hj,hl,he⟩ := (in_box hr hr hw h k eqn).second
  rw [Jet.val_real,eqn_value,eqn_value] at he
  have hf := eqn_bounds
  simp only [passesF,Bool.and_eq_true] at hf
  have hm := strong ((plus_ok hi (times_ok (num 400000) unitF_ok)).below hf.1.1.1.2)
    ((plus_ok hj (times_ok (num 11000) unitF_ok)).above hf.1.1.2)
    ((sub_ok hj (times_ok (num 11000) unitF_ok)).below hf.1.2)
    ((plus_ok hl (times_ok (num 220) unitF_ok)).below hf.2) (u-t) (v-d)
  unfold linear
  linarith only [he,hm]

lemma env_bend (hr : r∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (h : Hot t d) (k : Hot u v) :
    secondForm r w u v-secondForm r w t d ≤ linear (Jet.real r w t d env) (u-t) (v-d) := by
  obtain ⟨i,j,l,hi,hj,hl,he⟩ := (in_box hr hr hw h k env).second
  rw [Jet.val_real,env_value,env_value] at he
  have hf := env_bounds
  simp only [passesG,Bool.and_eq_true] at hf
  have hm := weak ((plus_ok (times_ok (num 2) hi) unitG_ok).below hf.1.1.1.2)
    ((plus_ok (times_ok (num 2) hj) unitG_ok).above hf.1.1.2)
    ((sub_ok (times_ok (num 2) hj) unitG_ok).below hf.1.2)
    ((plus_ok (times_ok (num 5) hl) unitG_ok).below hf.2) (u-t) (v-d)
  unfold linear
  linarith only [he,hm]

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
