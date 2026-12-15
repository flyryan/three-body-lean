module

public import ThreeBody.SpaceFlyoutTorques

/-! # Integrating inverse powers of a growing distance without singular times -/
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
/-- An integrable slope bound on a ray whose measured clearance
increases at speed at least v. The conclusion includes all finite
times on the ray. -/
theorem power_tail {m : ℝ → E} {p q : ℝ → ℝ} {n : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hv : 0 < v)
    (hp : ∀ t ≥ T, 0 < p t) (hg : Tendsto p atTop atTop)
    (hq : ∀ t ≥ T, v ≤ q t) (hd : ∀ t ≥ T, HasDerivAt p (q t) t)
    (hm : ∀ t ≥ T, ∃ w, HasDerivAt m w t ∧ ‖w‖ ≤ a / p t ^ (n+1)) :
    ∃ W : E, Tendsto m atTop (𝓝 W) ∧
      ∀ t ≥ T, ‖W - m t‖ ≤ a / ((n:ℝ)*v*p t^n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let g := fun t => a / ((n:ℝ)*v*p t^n)
  have hl : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop hn.ne').comp hg).const_mul_atTop (mul_pos hn' hv))
  apply limit_control (T:=T) hl
  intro s t hs ht
  have ht' := hp t (hs.trans ht)
  have hz : 0 ≤ g t := by unfold g; positivity
  refine le_trans ?_ (sub_le_self (g s) hz)
  apply displacement (m:=m) (g₀:=g) ht
  intro u hu
  have hx := hs.trans hu.1
  have hy := hp u hx
  obtain ⟨w,hw,hi⟩ := hm u hx
  refine ⟨w,-(a*q u/(v*p u^(n+1))),hw,?_,?_⟩
  · convert! (hasDerivAt_const u a).div (((hd u hx).pow n).const_mul ((n:ℝ)*v))
      (by dsimp; positivity) using 1
    rw [zero_mul,zero_sub,pow_succ,Pi.pow_apply]
    have he : p u^(n-1)*p u = p u^n := by
      rw [←pow_succ,Nat.sub_add_cancel hn]
    field_simp
    linear_combination q u * he
  rw [neg_neg]
  refine hi.trans ?_
  field_simp
  exact hq u hx

lemma Tail.positive (i : Tail M e L D f T v) (ht : T ≤ t) :
    0 < clearance M L f t :=
  sub_pos.mpr (i.far.trans_le ((le_add_of_nonneg_right
    (mul_nonneg i.pace.le (sub_nonneg.mpr ht))).trans (i.grows t ht)))

lemma Tail.clear (i : Tail M e L D f T v) (ht : T ≤ t) :
    clearance M L f t ≤ separation (f t) := below M (i.short _ ht).le

lemma Tail.apart (i : Tail M e L D f T v) (ht : T ≤ t) : 0 < separation (f t) :=
  (i.positive ht).trans_le (i.clear ht)

lemma Tail.clear_rate (i : Tail M e L D f T v) (H : Flight M e D f) (ht : T ≤ t) :
    HasDerivAt (clearance M L f) (radialSpeed M f t) t :=
  (outer_rate (H.laws _ (i.future ht)) (i.apart ht)
    (i.pos.trans (sub_pos.mp (i.positive ht)))).sub_const _

lemma Tail.widen (i : Tail M e L D f T v) :
    Tendsto (clearance M L f) atTop atTop := by
  change Tendsto (fun t => rho M f t-L) atTop atTop
  simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-L) i.farther

end BoundedPair
end Tidal

end ThreeBody.Space
