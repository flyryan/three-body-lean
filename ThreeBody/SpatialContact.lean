module

public import ThreeBody.SpatialGlobal
public import ThreeBody.SpaceBinary

/-! # Simple zeros of the spatial roots and isolation of every two-body collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

structure Run (M : Masses) (e : ℝ) (z : ℝ → Phase) : Prop where
  full : Full M e z
  valid : ∀ t, Valid M e (z t)

def Clear (z : ℝ → Phase) (t : ℝ) := 0 < vol (z t)

lemma clear_open (hc : Continuous z) : IsOpen {t | Clear z t} :=
  isOpen_lt continuous_const (vol_continuous.comp hc)

lemma simple_root {x : ℝ → U} {v : U} (h : HasDerivAt x (k • v) t)
    (hk : 0 < k) (hv : v ≠ 0) : ∀ᶠ s in 𝓝[≠] t, 0 < ‖x s‖^2 := by
  filter_upwards [h.eventually_ne (c := 0) (smul_ne_zero hk.ne' hv)] with s hs
  exact pow_pos (norm_pos_iff.mpr hs) _

lemma clear_punctured (h : Valid M e (z t)) (hp : 0 < R (z t))
    (hd : HasDerivAt z (flow M e (z t)) t) :
    ∀ᶠ s in 𝓝[≠] t, Clear z s := by
  have hh := hd.continuousAt
  have hb := β_pos M e (z t)
  rcases (vol_nonneg (z t)).eq_or_lt with hv|hv
  · have h₁ (ha : 0 < r₁ (z t)) : ∀ᶠ s in 𝓝[≠] t, 0 < r₁ (z s) :=
      ((r₁_continuous.continuousAt.comp hh).eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds
    have h₂ (ha : 0 < r₂ (z t)) : ∀ᶠ s in 𝓝[≠] t, 0 < r₂ (z s) :=
      ((r₂_continuous.continuousAt.comp hh).eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds
    have h₃ (ha : 0 < r₃ (z t)) : ∀ᶠ s in 𝓝[≠] t, 0 < r₃ (z s) :=
      ((r₃_continuous.continuousAt.comp hh).eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds
    rcases h.binary hp hv.symm with ⟨_,a,b,c⟩|⟨_,a,b,c⟩|⟨_,a,b,c⟩
    · have hx : HasDerivAt (fun s => (z s).1.1) (β M e (z t) • (field M e (z t)).1.1) t :=
        hd.fst.fst
      filter_upwards [simple_root hx hb c,h₂ a,h₃ b] with s hr hs ht
      exact (vol_pos _).mpr ⟨hr,hs,ht⟩
    · have hx : HasDerivAt (fun s => (z s).1.2.1) (β M e (z t) • (field M e (z t)).1.2.1) t :=
        hd.fst.snd.fst
      filter_upwards [simple_root hx hb c,h₃ a,h₁ b] with s hr hs ht
      exact (vol_pos _).mpr ⟨ht,hr,hs⟩
    · have hx : HasDerivAt (fun s => (z s).1.2.2) (β M e (z t) • (field M e (z t)).1.2.2) t :=
        hd.fst.snd.snd
      filter_upwards [simple_root hx hb c,h₁ a,h₂ b] with s hr hs ht
      exact (vol_pos _).mpr ⟨hs,ht,hr⟩
  exact ((vol_continuous.continuousAt.comp hh).eventually (lt_mem_nhds hv)).filter_mono
    nhdsWithin_le_nhds

namespace Run
variable (H : Run M e z)
include H

lemma clear (t : ℝ) : ∀ᶠ s in 𝓝[≠] t, Clear z s :=
  clear_punctured (H.valid t) (H.full t).1 (H.full t).2

lemma pieces (T : ℝ) : Sundman.Pieces T (Clear z) := by
  intro t _
  have he := (H.clear t).filter_mono (nhdsGT_le_nhdsNE t)
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨b,hb,fun _ hu => h hu⟩

theorem finitely_many (a b : ℝ) : {s ∈ Icc a b | ¬ Clear z s}.Finite := by
  have hc : IsCompact {s ∈ Icc a b | ¬ Clear z s} :=
    isCompact_Icc.inter_right (clear_open H.full.cont).isClosed_compl
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  obtain ⟨v,hv,ho,htv⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (H.clear t))
  refine ⟨v,ho,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨htv,ht⟩,?_⟩⟩
  rintro s ⟨hs,_,h⟩
  exact by_contra (fun hn => h (hv hs hn))

end Run

end ThreeBody.Space
