module

public import ThreeBody.SpatialTidalRates

/-! # Strict outward speed and linear growth of the exterior gap -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

/-- A regular interval on which a coarse separation hypothesis holds. -/
structure Arc (b : Bounds M) (f : ℝ → Triple3) (T t : ℝ) : Prop where
  time : T ≤ t
  initial : b.Check (f T) (deriv f T)
  zone : ∀ s ∈ Icc T t, b.Zone (f s)
  velocity : ∀ s ∈ Icc T t, HasDerivAt f (deriv f s) s
  force : ∀ s ∈ Icc T t, HasDerivAt (deriv f) (M.accel (f s)) s

namespace Arc

lemma restrict (h : b.Arc f T t) (hs : s ∈ Icc T t) : b.Arc f T s :=
  let sub : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
  ⟨hs.1,h.initial,fun _ hu => h.zone _ (sub hu),fun _ hu => h.velocity _ (sub hu),
    fun _ hu => h.force _ (sub hu)⟩

lemma fast (h : b.Arc f T t)
    (hs : ∀ s ∈ Icc T t, 0 ≤ Flyout.speed M (f s) (deriv f s)) :
    b.v < Flyout.speed M (f t) (deriv f t) := by
  have ht := right_mem_Icc.mpr h.time
  refine (h.zone t ht).fast (hs t ht) (h.initial.speed_bound.trans ?_)
  exact increase (p₀:=fun s => b.surplus (f s) (deriv f s)) h.time
    (fun s hu => surplus_rate (h.zone s hu) (h.velocity s hu) (h.force s hu) (hs s hu))

/-- Once a continuous inequality is strict at the end of each prefix where
its weak form held, it stays strict on the original interval. -/
lemma strict_prefix {q : ℝ → ℝ} (ht : T ≤ t) (hi : 0 ≤ q T)
    (hc : ∀ s ∈ Icc T t, ContinuousAt q s)
    (hh : ∀ s ∈ Icc T t, (∀ u ∈ Icc T s, 0 ≤ q u) → 0 < q s) : 0 < q t := by
  apply hh t (right_mem_Icc.mpr ht)
  have hq : IsClosed ({s | 0 ≤ q s} ∩ Icc T t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (continuousOn_const (c:=0))
      (show ContinuousOn q (Icc T t) from fun s hs => (hc s hs).continuousWithinAt)
  change Icc T t ⊆ {s | 0 ≤ q s}
  refine hq.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi ?_
  intro s hs h
  have hu := Ico_subset_Icc_self hs
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [(hc s hu).eventually_const_lt (hh s hu (fun _ hx => h hx))]
    with u hp
  exact hp.le

theorem rapid (h : b.Arc f T t) : b.v < Flyout.speed M (f t) (deriv f t) := by
  have hp (s : ℝ) (hs : s ∈ Icc T t) : 0 < Flyout.speed M (f s) (deriv f s) := by
    have g := h.restrict hs
    apply strict_prefix (q:=fun r => Flyout.speed M (f r) (deriv f r)) hs.1 h.initial.forward.le
    · exact fun r hr => (speed_rate (g.zone r hr) (g.velocity r hr) (g.force r hr)).continuousAt
    exact fun _ hr hx => b.pace.trans ((g.restrict hr).fast hx)
  exact h.fast fun s hs => (hp s hs).le

theorem growth (h : b.Arc f T t) : b.gap (f T) + b.v*(t-T) ≤ b.gap (f t) := by
  have hg := increase (p₀:=fun s => b.gap (f s)-b.v*s) h.time fun s hs =>
    ⟨_,(b.gap_rate (h.zone s hs) (h.velocity s hs)).sub ((hasDerivAt_id' s).const_mul b.v),
      by linarith only [(h.restrict hs).rapid]⟩
  linarith only [hg]

end Arc

end Bounds

end Tidal

end ThreeBody.Space
