module

public import ThreeBody.SpaceFlyoutAnnulus

/-! # Positive escape speed under an annulus hypothesis -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- The output of a radial comparison, without any test for inner energy
or angular momentum yet. -/
structure Outgoing (M : Masses) (f : ℝ → Triple3) (B U v : ℝ) : Prop where
  pace : 0 < v
  far : ∀ t ≥ U, 0 < gap M f B t
  rapid : ∀ t ≥ U, v < velocity M f t
  growth : ∀ t ≥ U, gap M f B U + v*(t-U) ≤ gap M f B t

lemma Outgoing.leaves (h : Outgoing M f B U v) : Tendsto (gap M f B) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (x/v+U)] with t ht hy
  have hm := (div_le_iff₀ h.pace).mp (show x/v ≤ t-U by linarith only [hy])
  linarith only [h.growth t ht,h.far U le_rfl,hm]

lemma Outgoing.unbounded (h : Outgoing M f B U v) : Tendsto (rho M f) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro x
  filter_upwards [h.leaves.eventually (eventually_ge_atTop (x-B))] with t ht
  exact (sub_le_sub_iff_right B).mp ht

section
variable (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
  (hu : T ≤ U) (hv : 0 < v) (hi : 0 < velocity M f U)
  (hc : v^2 ≤ velocity M f U ^ 2 - 2*(M.G*M.total)/gap M f B U)

include h H hu hv hi hc

lemma Annulus.fast_until (ht : U ≤ t) (hz : ∀ s ∈ Icc U t, 0 < gap M f B s) :
    v < velocity M f t := by
  let b := h.scale M hv
  have H₀ : b.v ^ 2 ≤ b.surplus (f U) (deriv f U) := by
    unfold Bounds.surplus
    rw [h.distance]
    exact hc
  have zone (s : ℝ) (hs : s ∈ Icc U t) : b.Zone (f s) :=
    h.zone hv (hu.trans hs.1) (hz s hs)
  have motion (s : ℝ) (hs : s ∈ Icc U t) := h.motion H (hu.trans hs.1) (hz s hs)
  have step (s : ℝ) (hs : s ∈ Icc U t) (hx : ∀ u ∈ Icc U s, 0 ≤ velocity M f u) :
      v < velocity M f s := by
    refine (zone s hs).fast (hx s (right_mem_Icc.mpr hs.1)) (H₀.trans ?_)
    refine increase (p₀ := fun u => b.surplus (f u) (deriv f u)) hs.1 ?_
    intro u hsu
    have he := Icc_subset_Icc_right hs.2 hsu
    exact Bounds.surplus_rate (zone u he) (motion u he).1 (motion u he).2 (hx u hsu)
  apply step t (right_mem_Icc.mpr ht)
  intro s hs
  apply le_of_lt
  apply Bounds.Arc.strict_prefix (q := velocity M f) hs.1 hi.le
  · intro u hx
    have he := Icc_subset_Icc_right hs.2 hx
    exact (Bounds.speed_rate (zone u he) (motion u he).1 (motion u he).2).continuousAt
  exact fun u hx hy => hv.trans (step u (Icc_subset_Icc_right hs.2 hx) hy)

lemma Annulus.grow_until (ht : U ≤ t) (hz : ∀ s ∈ Icc U t, 0 < gap M f B s) :
    gap M f B U + v*(t-U) ≤ gap M f B t := by
  have hh := increase (p₀:=fun s => gap M f B s - v*s) ht fun s hs =>
    ⟨_,(h.rate H (hu.trans hs.1) (hz s hs)).sub ((hasDerivAt_id' s).const_mul v),
      by rw [mul_one]; exact sub_nonneg.mpr (h.fast_until H hu hv hi hc hs.1 (fun u hsu => hz u (Icc_subset_Icc_right hs.2 hsu))).le⟩
  linarith only [hh]

lemma Annulus.outgoing (hd : 0 < gap M f B U) : Outgoing M f B U v := by
  have hz (t : ℝ) (ht : U ≤ t) : ∀ s ∈ Icc U t, 0 < gap M f B s := by
    let R := {s | gap M f B U / 2 ≤ gap M f B s}
    have closed : IsClosed (R ∩ Icc U t) := by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le (continuousOn_const (c:=gap M f B U / 2))
        (show ContinuousOn (gap M f B) (Icc U t) from
          fun _ hs => (h.continuous H (hu.trans hs.1)).continuousWithinAt)
    have hboot : Icc U t ⊆ R := by
      refine closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (show gap M f B U / 2 ≤ gap M f B U by linarith only [hd]) ?_
      intro s hs hp
      have hg := h.grow_until H hu hv hi hc hs.1
        (fun _ ha => (div_pos hd (by norm_num : (0:ℝ) < 2)).trans_le (hp ha))
      have hh : gap M f B U / 2 < gap M f B s := by
        linarith only [hg,hd,mul_nonneg hv.le (sub_nonneg.mpr hs.1)]
      apply mem_nhdsWithin_of_mem_nhds
      filter_upwards [(h.continuous H (hu.trans hs.1)).eventually_const_lt hh] with u he
      exact he.le
    exact fun _ ha => (div_pos hd (by norm_num : (0:ℝ) < 2)).trans_le (hboot ha)
  exact ⟨hv,fun t ht => hz t ht t (right_mem_Icc.mpr ht),
    fun t ht => h.fast_until H hu hv hi hc ht (hz t ht),
    fun t ht => h.grow_until H hu hv hi hc ht (hz t ht)⟩
end

theorem Breakout.outgoing (hr : Breakout M f B U) (h : Annulus f D T a B)
    (H : MaximalFlight M Q V D f) (hu : T ≤ U) : ∃ v, Outgoing M f B U v :=
  ⟨_,h.outgoing H hu (Real.sqrt_pos.mpr (sub_pos.mpr hr.energy)) hr.positive
    (Real.sq_sqrt (sub_pos.mpr hr.energy).le).le hr.far⟩

end Detection

end Tidal

end ThreeBody.Space
