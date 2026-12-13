module

public import ThreeBody.SpatialOrdinary

/-! # Recovering collision data from agreement on just one side of a time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

structure Seen (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) (z : ℝ → Phase) : Prop where
  run : Run M e z
  near : ∃ᶠ s in 𝓝[≠] t, record M e z t s = f s

lemma derivative_fixed {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : ℝ → A} {v w : A} (hf : HasDerivAt f v t) (hg : HasDerivAt g w t)
    (h : ∃ᶠ s in 𝓝[≠] t, f s = g s) : v = w := by
  by_contra hv
  obtain ⟨s,he,hn⟩ := (h.and_eventually
    ((hf.sub hg).eventually_ne (c := 0) (sub_ne_zero.mpr hv))).exists
  exact hn (sub_eq_zero.mpr he)

lemma center_limit (t : ℝ) : Tendsto (fun u => u-t) (𝓝[≠] t) (𝓝[≠] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [sub_self, id] using
      ((tendsto_id (x := 𝓝 t)).sub_const t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact sub_ne_zero.mpr hu

namespace Seen
variable (H : Seen M e f t z)
include H

lemma agrees (hc : ContinuousAt f t) : pos M (z 0) = f t := by
  have h := tendsto_nhds_unique_of_frequently_eq
    (H.run.record_cont t |>.continuousAt (x := t) |>.continuousWithinAt (s := {t}ᶜ) |>.tendsto)
    (hc.continuousWithinAt.tendsto) H.near
  rwa [record,sub_self,H.run.starts.1] at h

lemma ordinary_velocity (G : Law M e f g t) (h : Sundman.ordinary (f t)) :
    vel M (z 0) = g t := by
  have ha : Sundman.ordinary (record M e z t t) := by
    rw [record,sub_self,H.run.starts.1,H.agrees G.cont]
    exact h
  have hh := derivative_fixed (H.run.record_acts ha).1 (G.regular h).2.2.1 H.near
  rwa [rates,sub_self,H.run.starts.2] at hh

lemma third {i : Triple3 → E} {v : E}
    (hr : HasDerivAt (fun s => i (orbit M e z s)) v 0)
    (h : DifferentiableAt ℝ (fun u => i (f u)) t) :
    v = deriv (fun s => i (f s)) t := by
  rw [← sub_self t] at hr
  exact derivative_fixed (hr.comp_sub_const t t) h.hasDerivAt
    (H.near.mono fun _ hh => congrArg i hh)

lemma direction {i : Triple3 → E}
    (hr : Tendsto (fun s => unitEdge (i (orbit M e z s))) (𝓝[≠] 0) (𝓝 x))
    (h : Tendsto (fun s => unitEdge (i (f s))) (𝓝[≠] t) (𝓝 y)) : x = y :=
  tendsto_nhds_unique_of_frequently_eq (hr.comp (center_limit t)) h
    (H.near.mono fun _ hh => congrArg (unitEdge ∘ i) hh)

end Seen

end ThreeBody.Space
