module

public import ThreeBody.Similarity
public import ThreeBody.Parabolic

/-!
# Equal masses. Two quantitative force inequalities

Write u for a normalized side length. A lower polynomial bound for
(4 - 13 u²/4) / u³, with equality at u = 1 and 2, controls the equator
without a compactness or limiting-central-configuration argument.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody

def equal : Euler (Fin 3) := Euler.symmetric 1 1 one_pos one_pos

namespace Equal

def part (u : ℝ) := (4-2*u^2)/u^3 - (2-u^2)/Real.sqrt 2
def poly (u : ℝ) := (51-55*u^2+10*u^4)/8

lemma near_poly {u : ℝ} (hu : 0 < u) (h : u ≤ 2) :
    poly u ≤ 4/u^3 - (13/4)*(1/u) := by
  have h0 : 0 ≤ (2-u)*(u-1)^2*(16+40*u+55*u^2+40*u^3+10*u^4) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)) (by positivity)
  unfold poly
  field_simp
  linarith only [h0]

lemma part_bound {u : ℝ} (hu : 0 < u) :
    (2-u^2)^2/u^3 ≤ part u := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (2-u^2)*(u^2)*(Real.sqrt 2-u) =
      (Real.sqrt 2-u)^2*(Real.sqrt 2+u)*u^2 := by
    linear_combination -u^2*(Real.sqrt 2-u)*hs
  have hp : 0 ≤ (2-u^2)*(u^2)*(Real.sqrt 2-u) := he.ge.trans' (by positivity)
  unfold part
  field_simp
  linarith only [hp]

lemma weight_bound {u : ℝ} (hu : 0 < u) :
    1/u ≤ part u + 1 := by
  have hh := part_bound hu
  rcases le_total 1 u with h|h
  · have hn := (show 0 ≤ (2-u^2)^2/u^3 by positivity).trans hh
    have hv : 1/u ≤ 1 := by rw [div_le_iff₀ hu]; simpa
    linarith
  · have h1 : u^2 ≤ 1 := by nlinarith
    have h2 : 1/u ≤ (2-u^2)^2/u^3 := by
      field_simp
      nlinarith [sq_nonneg (1-u^2)]
    linarith

lemma spread_bound {u : ℝ} (hu : 0 < u) (h : u ≤ 2) :
    (2-u^2)^2/8 ≤ part u := by
  refine le_trans ?_ (part_bound hu)
  apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hu 3)
  exact (pow_le_pow_left₀ hu.le h 3).trans (by norm_num)

structure Sides (u v w z : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  u2 : u ≤ 2
  v2 : v ≤ 2
  w2 : w ≤ 2
  sum : u^2 + v^2 + w^2 = 6
  fourth : u^4 + v^4 + w^4 = 18 - 6*z
  zpos : 0 < z
  zle : z ≤ 1

variable {u v w z : ℝ} (S : Sides u v w z)
include S

lemma near (hz : z ≤ 1/20) :
    (13/4)*(1/u+1/v+1/w) ≤ 4/u^3+4/v^3+4/w^3 := by
  have h1 := near_poly S.hu S.u2
  have h2 := near_poly S.hv S.v2
  have h3 := near_poly S.hw S.w2
  unfold poly at h1 h2 h3
  linarith only [S.sum,S.fourth,h1,h2,h3,hz]

lemma spread :
    (1-z)*(1/u+1/v+1/w) ≤ 5*((4/u^3+4/v^3+4/w^3) - 2*(1/u+1/v+1/w)) := by
  have h1 : 3/4*(1-z) ≤ part u + part v + part w := by
    linarith only [spread_bound S.hu S.u2,spread_bound S.hv S.v2,
      spread_bound S.hw S.w2,S.sum,S.fourth]
  have h2 : 1/u+1/v+1/w ≤ part u + part v + part w + 3 := by
    linarith only [weight_bound S.hu,weight_bound S.hv,weight_bound S.hw]
  have h3 : part u + part v + part w =
      (4/u^3+4/v^3+4/w^3) - 2*(1/u+1/v+1/w) := by
    have he {x : ℝ} (h : 0 < x) : (4-2*x^2)/x^3 = 4/x^3-2*(1/x) := by
      field_simp
    unfold part
    rw [he S.hu,he S.hv,he S.hw]
    have hsum : (2-u^2)/Real.sqrt 2+(2-v^2)/Real.sqrt 2+(2-w^2)/Real.sqrt 2 = 0 := by
      rw [← add_div,← add_div,show 2-u^2+(2-v^2)+(2-w^2) = 0 by linarith only [S.sum],zero_div]
    linarith only [hsum]
  have hp : 0 ≤ part u + part v + part w := by linarith only [h1,S.zle]
  rw [← h3]
  linarith only [h1,mul_nonneg S.zpos.le hp,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr S.zle)]

end Equal
end ThreeBody
