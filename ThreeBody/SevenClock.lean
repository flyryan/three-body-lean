module

public import ThreeBody.SevenMinimum

/-! # How sign checks, changes of time and residuals control a reported event -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
/-- The reparameterized time interval reaches the twelve-unit horizon. -/
structure Clock (τ : ℝ → ℝ) (L : ℝ) : Prop where
  positive : 0 < L
  zero : τ 0 = 0
  finish : 12 ≤ τ L
  cont : ContinuousOn τ (Icc 0 L)
  strict : StrictMonoOn τ (Icc 0 L)

namespace Clock
variable {τ f : ℝ → ℝ} {L t s : ℝ} (C : Clock τ L)
include C

theorem reaches (ht : t ∈ Ioo (0:ℝ) 12) :
    ∃ s ∈ Ioo (0:ℝ) L, τ s = t :=
  intermediate_value_Ioo C.positive.le C.cont
    ⟨C.zero.trans_lt ht.1, ht.2.trans_le C.finish⟩

theorem local_min (hs : s ∈ Ioo (0:ℝ) L) :
    IsLocalMin (f ∘ τ) s ↔ IsLocalMin f (τ s) := by
  have hi : Ioo 0 L ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  constructor
  · intro h
    have hh : {z | (f ∘ τ) s ≤ (f ∘ τ) z} ∈ 𝓝 s := h
    obtain ⟨l,r,hlr,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hi hh)
    obtain ⟨a,ha,ha'⟩ := exists_between hlr.1
    obtain ⟨b,hb,hb'⟩ := exists_between hlr.2
    have he : Icc a b ⊆ Ioo l r := fun _ hz => ⟨ha.trans_le hz.1,hz.2.trans_lt hb'⟩
    have hg : Icc a b ⊆ Icc 0 L :=
      fun _ hz => Ioo_subset_Icc_self (hw (he hz)).1
    have hab := ha'.trans hb
    have hs' := Ioo_subset_Icc_self hs
    have h1 := C.strict (hg (left_mem_Icc.mpr hab.le)) hs' ha'
    have h2 := C.strict hs' (hg (right_mem_Icc.mpr hab.le)) hb
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Ioo hab.le (C.cont.mono hg) hy
    exact (hw (he (Ioo_subset_Icc_self hz))).2
  intro h
  have hc := C.cont.continuousAt (mem_of_superset hi Ioo_subset_Icc_self)
  exact hc.preimage_mem_nhds (show {y | f (τ s) ≤ f y} ∈ 𝓝 (τ s) from h)

end Clock

/-- The distance has nonzero slope or is falling immediately to the right.
This condition can be used to rule out a minimum outside the brackets. -/
def Excluded (d : ℝ → ℝ) (s : ℝ) :=
  deriv d s ≠ 0 ∨ ∃ b > s, StrictAntiOn d (Icc s b)

theorem Excluded.no_minimum {d : ℝ → ℝ} {s : ℝ} (h : Excluded d s) :
    ¬IsLocalMin d s := by
  intro hm
  rcases h with h|⟨b,hb,h⟩
  · exact h hm.deriv_eq_zero
  have hh : {z | d s ≤ d z} ∈ 𝓝 s := hm
  obtain ⟨l,r,hlr,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨y,hy,hz⟩ := exists_between (lt_min hb hlr.2)
  have h' := lt_min_iff.mp hz
  exact (h (left_mem_Icc.mpr hb.le) ⟨hy.le,h'.1.le⟩ hy).not_ge
    (hw ⟨hlr.1.trans hy,h'.2⟩)

theorem descending_excludes {d g k : ℝ → ℝ} {s b : ℝ} (h : s < b)
    (hd : ContinuousOn d (Icc s b)) (hg : ContinuousOn g (Icc s b))
    (hn : ∀ z ∈ Ioo s b, deriv g z < 0) (hk : ∀ z ∈ Icc s b, 0 < k z)
    (he : ∀ z ∈ Ico s b, HasDerivAt d (k z*g z) z) : Excluded d s := by
  rcases ne_or_eq (g s) 0 with hs|hs
  · left
    rw [(he s (left_mem_Ico.mpr h)).deriv]
    exact mul_ne_zero (hk _ (left_mem_Icc.mpr h.le)).ne' hs
  have ha : StrictAntiOn g (Icc s b) :=
    strictAntiOn_of_deriv_neg (convex_Icc s b) hg (by rwa [interior_Icc])
  refine Or.inr ⟨b,h,strictAntiOn_of_deriv_neg (convex_Icc s b) hd ?_⟩
  rw [interior_Icc]
  intro z hz
  rw [(he z (Ioo_subset_Ico_self hz)).deriv]
  have hz' := Ioo_subset_Icc_self hz
  exact mul_neg_of_pos_of_neg (hk _ hz')
    ((ha (left_mem_Icc.mpr h.le) hz' hz.1).trans_eq hs)

/-- At a proposed root z, charge both the error in f(z) and the error from
moving z to the actual root. This applies to time or separation. -/
structure Approx (o : Output) (f : ℝ → ℝ) (a b x z m R : ℝ) : Prop where
  estimate : ∃ C ε : ℝ, 0 ≤ C ∧
    (∀ t ∈ Icc a b, DifferentiableAt ℝ f t) ∧
    (∀ t ∈ Icc a b, |deriv f t| ≤ C) ∧
    |f z - o.center x| ≤ ε ∧ C * (R/m) + ε ≤ o.width

theorem Approx.contains {o : Output} {f : ℝ → ℝ} {a b x z m R t : ℝ}
    (H : Approx o f a b x z m R) (hz : z ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : |z-t| ≤ R/m) : o.encloses x (f t) := by
  obtain ⟨C,ε,hc,hd,hm,he,hw⟩ := H.estimate
  have hn := Convex.norm_image_sub_le_of_norm_deriv_le hd
    (fun s hs => by rw [Real.norm_eq_abs]; exact hm s hs) (convex_Icc a b) hz ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm t z] at hn
  exact (abs_sub_le (f t) (f z) _).trans
    ((add_le_add (hn.trans (mul_le_mul_of_nonneg_left h hc)) he).trans hw)

end Seven

end ThreeBody
