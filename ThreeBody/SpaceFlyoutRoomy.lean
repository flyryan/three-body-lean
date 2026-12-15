module

public import ThreeBody.SpaceFlyoutParabola

/-! # A bounded pair at nonnegative energy forces linear escape -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- The outcome with no requirement on A. -/
def Confined (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ B, 0 < B ∧ ∀ᶠ t in atTop, t ∈ D ∧ innerRadius (f t) ≤ B

lemma Outcome.confined (h : Outcome D f) : Confined D f := by
  obtain ⟨⟨S,_,_,hd,_⟩,T,B,hb,h⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop T] with t hs ht
  exact ⟨hd hs,h _ ht⟩

/-- Linear escape faster than the speed that could consume the entire
nonnegative total energy. -/
def Roomy (M : Masses) (e : ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ c, 0 < c ∧ 2*e < outerMass M*c^2 ∧ ∀ᶠ t in atTop, c*t ≤ rho M f t

lemma quadratic_dominates (a b : ℝ) (h : v < k) :
    ∀ᶠ t : ℝ in atTop, v*t^2 < a+b*t+k*t^2 := by
  have hw : Tendsto (fun t : ℝ => (k-v)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-a),
    hw.eventually (eventually_gt_atTop (1-b))] with t ht ha hd
  linarith only [ha,mul_lt_mul_of_pos_right hd ht]

lemma linear_growth (H : Flight M e D f)
    (hb : ∀ᶠ t in atTop, t ∈ D ∧ innerRadius (f t) ≤ B)
    (hc : outerMass M*c^2 < 2*e + binding M/B) :
    ∀ᶠ t in atTop, c*t ≤ rho M f t := by
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop 0))
  obtain ⟨a,b,h⟩ := outer_gain (B:=B) H (hS _ le_rfl).2 (fun _ hu => (hS _ hu).1.1)
    (fun _ hu => (hS _ hu).1.2)
  filter_upwards [eventually_ge_atTop S,quadratic_dominates a b hc] with t ht hh
  have hq : outerMass M*(c*t)^2 < outerMass M*rho M f t^2 := by
    rw [mul_pow,←mul_assoc]
    exact hh.trans_le (h t ht)
  have hx := lt_of_mul_lt_mul_left hq (outer_pos M).le
  exact le_of_not_gt fun hlt => hx.not_ge (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)

lemma Confined.roomy (i : Confined D f) (H : Flight M e D f) (he : 0 ≤ e) :
    Roomy M e f := by
  obtain ⟨B,hB,hb⟩ := i
  have hw := div_pos (binding_pos M) hB
  have hp := outer_pos M
  let c := √((2*e + binding M/B/2)/outerMass M)
  have hz := div_pos (add_pos_of_nonneg_of_pos (mul_nonneg two_pos.le he)
    (div_pos hw two_pos)) hp
  have hc : outerMass M*c^2 = 2*e + binding M/B/2 := by
    unfold c
    rw [Real.sq_sqrt hz.le,mul_div_cancel₀ _ hp.ne']
  refine ⟨c,Real.sqrt_pos.mpr hz,?_,linear_growth H hb ?_⟩ <;> linarith only [hc,hw]

lemma Outcome.roomy (i : Outcome D f) (H : Flight M e D f) :
    Roomy M e f := by
  rcases le_or_gt 0 e with he|he
  · exact i.confined.roomy H he
  obtain ⟨⟨T,c,hc,_,hg⟩,S,B,_,hb⟩ := i
  refine ⟨c/2,div_pos hc two_pos,(mul_neg_of_pos_of_neg two_pos he).trans
    (mul_pos (outer_pos M) (sq_pos_of_pos (div_pos hc two_pos))),?_⟩
  have ht : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S,
    ht.eventually (eventually_ge_atTop (2*B))] with t ht hs hv
  have hh : separation (f t) - rho M f t ≤ B :=
    (abs_le.mp (Ejection.near_pair M (f t))).2.trans (hb t hs)
  linarith only [hh,hg t ht,hv]

end BoundedPair
end Tidal

end ThreeBody.Space
