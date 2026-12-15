module

public import ThreeBody.SpaceFlyoutCoulombDilation

/-! # A smooth comparison for the distance through collisions -/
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
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

def smooth (r : ℝ) (f : ℝ → Triple3) (t : ℝ) := √(lengthAt f t ^ 2+r^2)

lemma smooth_pos (hr : 0 < r) (f : ℝ → Triple3) (t : ℝ) : 0 < smooth r f t :=
  Real.sqrt_pos.mpr (by positivity)

lemma smooth_ge (r : ℝ) (f : ℝ → Triple3) (t : ℝ) : lengthAt f t ≤ smooth r f t :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg r))

lemma smooth_rate (ht : j.T < t) (hr : 0 < r) :
    HasDerivAt (smooth r f) (pairing f t / smooth r f t) t := by
  have hp : 0 < lengthAt f t ^ 2 + r^2 := by positivity
  convert! ((j.squared ht).add_const (r^2)).sqrt hp.ne' using 1
  unfold smooth
  ring

lemma slope_upper (ht : j.T ≤ t) (hr : 0 < r) (hv : 0 < v) (hb : 0 < b)
    (h₁ : 2*instant M e f t ≤ b) (h₂ : (v^2-b)*r = gm M) :
    pairing f t / smooth r f t ≤ v := by
  have hx : 0 ≤ lengthAt f t := norm_nonneg _
  have h₃ := smooth_pos hr f t
  have h₄ : 0 < v^2-b := pos_of_mul_pos_left (h₂.symm ▸ gm_pos M) hr.le
  rw [div_le_iff₀ h₃]
  apply le_of_sq_le_sq _ (mul_pos hv h₃).le
  rw [mul_pow, smooth,Real.sq_sqrt (by positivity)]
  refine (j.kinetic ht).trans ?_
  rw [←h₂]
  nlinarith only [mul_nonneg (sq_nonneg (lengthAt f t-r)) h₄.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (lengthAt f t)),
    mul_nonneg hb.le (sq_nonneg r)]

lemma cone (hv : 0 < v) (hh : 2*j.limit < v^2) :
    ∃ A : ℝ, ∀ᶠ t in atTop, lengthAt f t ≤ v*t+A := by
  obtain ⟨b,hb,hv'⟩ := exists_between (max_lt (sq_pos_of_pos hv) hh)
  obtain ⟨hb₀,hb₁⟩ := max_lt_iff.mp hb
  let r := gm M/(v^2-b)
  have hr : 0 < r := div_pos (gm_pos M) (sub_pos.mpr hv')
  have he : (v^2-b)*r = gm M := mul_div_cancel₀ _ (sub_pos.mpr hv').ne'
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop j.T).and ((j.energy.const_mul 2).eventually_lt_const hb₁))
  refine ⟨smooth r f T-v*T,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have hl : v*T - smooth r f T ≤ v*t - smooth r f t := by
    apply increase (p₀:=fun s => v*s-smooth r f s) ht
    intro s hs
    obtain ⟨hk,hi⟩ := hT s hs.1
    exact ⟨_,((hasDerivAt_id' s).const_mul v).sub (j.smooth_rate hk hr),
      by simpa using j.slope_upper hk.le hr hv hb₀ hi.le he⟩
  linarith only [smooth_ge r f t,hl]

lemma cone_eventual (hv : 0 < v) (hh : 2*j.limit < v^2) :
    ∀ᶠ t in atTop, lengthAt f t < v*t := by
  obtain ⟨b,hb,hv'⟩ := exists_between (show √(2*j.limit) < v from
    (Real.sqrt_lt' hv).mpr hh)
  have hb₀ := (Real.sqrt_nonneg _).trans_lt hb
  obtain ⟨A,hA⟩ := j.cone hb₀ ((Real.sqrt_lt' hb₀).mp hb)
  filter_upwards [hA,eventually_gt_atTop (A/(v-b))] with t ht ha
  linarith only [ht,(div_lt_iff₀ (sub_pos.mpr hv')).mp ha]

lemma sublinear (hh : j.limit ≤ 0) :
    Tendsto (fun t => lengthAt f t/t) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [j.late] with t ht
    exact ha.trans_le (div_nonneg (norm_nonneg _) (j.pos ht).le)
  intro b hb
  filter_upwards [j.late,j.cone_eventual hb (by nlinarith)] with t ht hi
  exact (div_lt_iff₀ (j.pos ht)).mpr hi

end Channel

end Tidal.LongRange

end ThreeBody.Space
