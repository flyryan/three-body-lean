module

public import ThreeBody.OrbitShape

/-! # The signed outer-distance difference is continuous and vanishes only at the switch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

variable [CompleteSpace E]

def reading (A : Axes E) (M : Masses) (e c : ℝ) :=
  difference (landing M (place A M e c))

lemma reading_cont (A : Axes E) (M : Masses) (he : 0 < e) (hc : |c| < 1) :
    ContinuousAt (fun p : ℝ × ℝ => reading A M p.1 p.2) (e,c) := by
  have hp : ContinuousAt (fun p : ℝ × ℝ => place A M p.1 p.2) (e,c) := by
    unfold place ray
    fun_prop (disch := exact he.ne')
  have hq : ContinuousAt (fun p : ℝ × ℝ => landing M (place A M p.1 p.2)) (e,c) :=
    (landing_continuous M (placed A M he hc).1).tendsto.comp hp.tendsto
  exact (hq.snd.fst.sub hq.fst).norm.sub (hq.snd.snd.sub hq.fst).norm

lemma reading_at (A : Axes E) (M : Masses) (hq : triangle Q) :
    reading A M (ratio M Q) (cosine M Q) = ‖x Q‖⁻¹ * difference (landing M Q) := by
  obtain ⟨hp,hr,hc,hu⟩ := placed A M (ratio_pos M hq) (cosine_strict M hq)
  have h := (same_shape M hp hq hr hc).2.2
  rwa [hu,inv_one,one_mul] at h

open Classical in
def binaryAngle (A : Axes E) (M : Masses) (e : ℝ) : ℝ :=
  if h : ∃ c : ℝ, |c| < 1 ∧ PairHit (landing M (place A M e c)) then h.choose else 0

lemma angle_spec (A : Axes E) (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), |binaryAngle A M e| < 1 ∧
    PairHit (landing M (place A M e (binaryAngle A M e))) ∧
    ∀ c, |c| < 1 → (reading A M e c = 0 ↔ c = binaryAngle A M e) := by
  filter_upwards [one_angle A M,uniform_endpoint E M,self_mem_nhdsWithin] with e h hU he
  have hh : ∃ c : ℝ, |c| < 1 ∧ PairHit (landing M (place A M e c)) := h.exists
  unfold binaryAngle
  rw [dite_eq_left hh]
  refine ⟨hh.choose_spec.1,hh.choose_spec.2,?_⟩
  intro c hc
  have hp := placed A M (show 0 < e from he) hc
  have hx := hU _ hp.1 hp.2.1
  rw [reading,difference,sub_eq_zero,← hit_iff hx.1 hx.2]
  exact ⟨fun hi => h.unique ⟨hc,hi⟩ hh.choose_spec,fun heq => heq.symm ▸ hh.choose_spec.2⟩

theorem binary_slope (A : Axes E) (M : Masses) :
    Tendsto (fun e => binaryAngle A M e / e) (𝓝[>] (0:ℝ)) (𝓝 (switch M)) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [angle_spec A M,uniform_localization E M hd,self_mem_nhdsWithin]
    with e h hl he
  have hp := placed A M (show 0 < e from he) h.1
  have hh := hl _ hp.1 hp.2.1 h.2.1
  rw [tilt,hp.2.1,hp.2.2.1] at hh
  rwa [Real.dist_eq]

end Far

end ThreeBody.Release
