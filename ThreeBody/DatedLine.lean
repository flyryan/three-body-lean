module

public import ThreeBody.LineClock
public import ThreeBody.MinimumTime

/-! # At a prescribed time a first lineup fixes a single motion up to rigid placement -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Binary

/-- At a collinear target the direction perpendicular to the line
cannot be read off. The same rigid transformation must work at all times. -/
def DatedLine (M : Masses) (T : ℝ) (Q : Bodies E) : Prop :=
  ∃ q v : ℝ → Bodies E, FirstContact M T q v ∧ q T = Q ∧
    ∀ p w : ℝ → Bodies E, FirstContact M T p w → p T = Q →
      ∃ (R : E ≃ₗᵢ[ℝ] E) (b : E), (∀ t ∈ Icc 0 T, placeAt R b (q t) = p t) ∧
        ∀ t ∈ Ico 0 T, placeAt R 0 (v t) = w t

theorem date_of_lengths (H : FirstContact M T q v) (he : distances (q T) = distances Q) :
    DatedLine M T Q := by
  obtain ⟨R,a,ha⟩ := (distances_eq.mp he).placement
  let G := H.place R a
  refine ⟨_,_,G,ha,?_⟩
  intro p w K hk
  have hu := distances_eq.mp (congrArg distances (ha.trans hk.symm))
  exact G.toContact.congruent K.toContact le_rfl
    (G.toContact.same_clock K.toContact hu rfl 0 (left_mem_Icc.mpr H.time.le))

theorem unique_release (H : DatedLine M T Q) :
    ∃! y : Triple, ∃ q v, FirstContact M T q v ∧ q T = Q ∧ distances (q 0) = y := by
  obtain ⟨q,v,G,hq,hg⟩ := H
  refine ⟨_,⟨_,_,G,hq,rfl⟩,?_⟩
  rintro y ⟨p,w,K,hp,rfl⟩
  obtain ⟨R,a,ha,_⟩ := hg _ _ K hp
  rw [← ha _ (left_mem_Icc.mpr G.time.le)]
  exact distances_eq.mpr (place_distances R a _)

lemma ray_small [ProperSpace E] (A : Axes E) (M : Masses) (hs : s ∈ lineSet) :
    ∃ b : ℝ, 0 < b ∧ ∀ a ∈ Ioc 0 b, Reachable E M 1 (a • s) := by
  obtain ⟨δ,hd,hw⟩ := nearby_origin A M one_pos
  have hc : Continuous (fun d : ℝ => ‖d • s‖) := (continuous_id.smul continuous_const).norm
  have ht := hc.tendsto 0
  rw [zero_smul,norm_zero] at ht
  obtain ⟨b,hb,he⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds hd)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨b,hb,fun a ha => ?_⟩
  apply ExistsUnique.exists (hw _ ⟨Hill.scaled_line hs.1 a,
    mul_nonneg ha.1.le hs.2.1,mul_nonneg ha.1.le hs.2.2.1,mul_nonneg ha.1.le hs.2.2.2⟩ ?_)
  rw [norm_smul,Real.norm_of_nonneg ha.1.le]
  rw [norm_smul,Real.norm_of_nonneg hb.le] at he
  exact (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg s)).trans_lt he

theorem all_late [ProperSpace E] (A : Axes E) (M : Masses) (hq : lineup Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ c, DatedLine M T Q := by
  obtain ⟨b,hb,hs⟩ := ray_small A M (line_mem hq)
  have hc := div_pos (timeBound_pos M one_pos) (factor_pos hb)
  refine ⟨_,hc,fun T ht => ?_⟩
  obtain ⟨q,v,H,he⟩ := Family.line_duration A hs hb (hc.trans_le ht)
    ((div_le_iff₀' (factor_pos hb)).mp ht)
  exact date_of_lengths H he

theorem ordinary_delay (H : DatedLine M T Q) (hs : Hill.positive (distances Q)) :
    minimumTime M (M.binding Q) ≤ T := by
  obtain ⟨q,v,G,hq,_⟩ := H
  have hi := G.rank 0 (left_mem_Ico.mpr G.time)
  have hh := Sundman.binding_pos M (Sundman.ordinary_triangle M hi)
  have hw := G.gap hh rfl (by rwa [hq])
  rw [hq] at hw
  have hz : M.binding (q 0) < M.binding Q :=
    (lt_add_of_pos_right _ (Hill.gain_pos M hh hs)).trans_le hw
  have hb := hh.trans hz
  have hf := gaps_by_binding hi hb hz.le
  apply Real.sqrt_le_iff.mpr
  exact ⟨G.time.le,G.toContact.initial_delay G.line (half_pos (gapBound_pos M hb))
    (hf.mono (by linarith))⟩

end Slice

end ThreeBody.Release
