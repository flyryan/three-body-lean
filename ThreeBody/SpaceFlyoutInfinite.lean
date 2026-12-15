module

public import ThreeBody.SpaceFlyoutLineData

/-! # An escaping body with a pair that collides in every four-unit window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Recurrent

lemma narrow (h : Physical system (system.energyOf startPos startVel) f t)
    (hs : 20 ≤ separation (f t)) : innerRadius (f t) ≤ 20/13 := by
  by_contra! hi
  have ho := outside_regular (lt_of_lt_of_le (by norm_num : (0:ℝ)<20) hs)
    (lt_trans (by norm_num : (0:ℝ)<20/13) hi)
  obtain ⟨ha,hc⟩ := le_min_iff.mp hs
  have hb : system.binding (f t) ≤ 3/4 := by
    have h₁ := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<20) ha
    have h₂ := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<20/13) hi.le
    have h₃ := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<20) hc
    have hh := add_le_add (add_le_add h₁ h₂) h₃
    apply le_trans _ (b:=1/20+1/(20/13)+1/20) (by norm_num)
    simpa only [system,Masses.binding,innerRadius,pair,one_mul] using hh
  have he := (h.regular ho).1
  rw [energy,Masses.energyOf] at he
  linarith only [he,hb,kinetic_nonneg system (deriv f t)]

/-- R is the outer Jacobi distance, d the smaller outsider distance.
The four bounds hold at every t ≥ 0 in physical time. -/
structure Persistent (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  future : Ici 0 ⊆ D
  outer : ∀ t ≥ 0, 24+3/4*t ≤ outerRadius system (f t)
  far : ∀ t ≥ 0, 20+3/4*t ≤ separation (f t)
  inner : ∀ t ≥ 0, innerRadius (f t) ≤ 20/13
  velocity : ∀ t ≥ 0, 3/4 < radialSpeed system f t

lemma permanent (A : MaximalFlight system startPos startVel D f) : Persistent D f := by
  obtain ⟨hi,hg,hq⟩ := initial A
  obtain ⟨v,hv,hx⟩ := hi.exit (journey A) short A.flight.origin
  have hv' : v^2 = 5/8 := by
    rw [hv,reserve,hq,hg]
    norm_num [Detection.gravity,system,Masses.total]
  have hn : 3/4 < v := by nlinarith only [hv',hx.pace]
  have hs (t : ℝ) (ht : 0 ≤ t) : 16+3/4*t ≤ gap system 4 (f t) := by
    have he := hx.far t ht
    rw [hg,sub_zero,distance] at he
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hn.le ht) _).trans he
  have ha (t : ℝ) (ht : 0 ≤ t) : 20+3/4*t ≤ separation (f t) := by
    linarith only [hs t ht,gap_sep system 4 (f t)]
  refine ⟨hx.future,?_,ha,?_,fun t ht => hn.trans (hx.speed t ht)⟩
  · intro t ht
    linarith only [hs t ht,gap_room system 4 (f t)]
  intro t ht
  exact narrow (A.flight.laws _ (hx.future ht)) ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) ht)).trans (ha _ ht))

theorem contacts (A : MaximalFlight system startPos startVel D f)
    (hs : 0 ≤ s) : ∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2 := by
  have hi := permanent A
  apply Line.hit (d:=20) (B:=20/13) (k:=4/5) A aligned.1 aligned.2
    (lt_add_of_pos_right s (by norm_num)) (hi.future hs)
    (hi.future (by exact add_nonneg hs (by norm_num : (0:ℝ)≤4))) (by norm_num)
  · intro u hu
    have ht := hs.trans hu.1
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) ht)).trans (hi.far _ ht)
  · exact fun u hu => hi.inner _ (hs.trans hu.1)
  · norm_num [gm,Detection.attraction,system]
  rw [add_sub_cancel_left]
  norm_num

theorem recurring_release :
    ∃ D f, MaximalFlight system startPos startVel D f ∧ Persistent D f ∧
      ∀ s ≥ 0, ∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2 := by
  obtain ⟨D,f,h⟩ := spatial system startPos startVel ordinary
  exact ⟨D,f,h,permanent h,fun _ hs => contacts h hs⟩

end Recurrent

end Ejection
end Tidal

end ThreeBody.Space
