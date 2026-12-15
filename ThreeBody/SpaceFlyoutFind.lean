module

public import ThreeBody.SpaceFlyoutRoomy
public import ThreeBody.SpaceFlyoutReadingAny

/-! # Finding a decisive sample at arbitrarily late times -/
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
/-- A persistent linear lower bound gives a high-speed sample however
late the observer starts. This does not require an asymptotic velocity. -/
lemma sample (H : Flight M e D f) (hd : Ici S ⊆ D)
    (hs : ∀ t ≥ S, B < rho M f t ∧ innerRadius (f t) ≤ B) (hB : 0 < B)
    (hc : ∀ t ≥ S, c*t ≤ rho M f t) (hv : v < c) :
    ∃ t ≥ S, v < radialSpeed M f t := by
  by_contra! hn
  have hw : Tendsto (fun t : ℝ => (c-v)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr hv)
  obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop S).and
    (hw.eventually (eventually_gt_atTop (rho M f S-v*S)))).exists
  have hg := increase (p₀:=fun u => v*u-rho M f u) ht fun u hu => by
    obtain ⟨ha,hb⟩ := hs _ hu.1
    have hp := (sub_pos.mpr ha).trans_le (below M hb)
    refine ⟨_,((hasDerivAt_id' u).const_mul v).sub
      (outer_rate (H.laws _ (hd hu.1)) hp (hB.trans ha)),?_⟩
    rw [mul_one]
    exact sub_nonneg.mpr (hn _ hu.1)
  linarith only [hg,hc t ht,hh]

lemma Roomy.find (h : Roomy M e f) (H : Flight M e D f)
    (i : Confined D f) (T : ℝ) : ∃ t ≥ T, t ∈ D ∧ Signal M e f t := by
  obtain ⟨B,hB,hb⟩ := i
  obtain ⟨c,hc,he,hg⟩ := h
  have hq : Continuous (fun x : ℝ => outerMass M*x^2) := continuous_const.mul (continuous_id.pow 2)
  obtain ⟨v,⟨hv,hx⟩,hy⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hc)).and
    (((hq.tendsto c).eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
  have hf : Tendsto (rho M f) atTop atTop :=
    tendsto_atTop_mono' atTop hg (tendsto_id.const_mul_atTop hc)
  obtain ⟨S,hS⟩ := eventually_atTop.1 ((eventually_ge_atTop T).and (hb.and (hg.and
    ((hf.eventually (eventually_gt_atTop (2*B))).and
      ((hf.eventually (eventually_gt_atTop (4*Detection.gravity M/v^2))).and
        (hf.eventually (eventually_gt_atTop (4*Ejection.weight M/(outerMass M*v^2-2*e)))))))))
  obtain ⟨t,ht,ht'⟩ := sample H (S:=S) (fun _ hu => (hS _ hu).2.1.1)
    (fun _ hu => ⟨(by linarith only [hB,(hS _ hu).2.2.2.1]),(hS _ hu).2.1.2⟩) hB
    (fun _ hu => (hS _ hu).2.2.1) hx
  obtain ⟨hl,⟨hd,hr⟩,_,ha,hg',hw⟩ := hS t ht
  exact ⟨t,hl,hd,enough hv hy ht' hr ha hg' hw⟩

theorem Outcome.observation (i : Outcome D f) (H : Flight M e D f) :
    ∃ t ∈ D, Signal M e f t := by
  obtain ⟨t,_,ht,hi⟩ := (i.roomy H).find H i.confined 0
  exact ⟨t,ht,hi⟩

theorem Confined.observation (i : Confined D f) (H : Flight M e D f) (he : 0 ≤ e) :
    ∃ t ∈ D, Signal M e f t := by
  obtain ⟨t,_,ht,hi⟩ := (i.roomy H he).find H i 0
  exact ⟨t,ht,hi⟩

end BoundedPair
end Tidal

end ThreeBody.Space
