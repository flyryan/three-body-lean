module

public import ThreeBody.TiltUniform

/-! # A binary at every sufficiently small positive separation ratio -/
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

def finalDifference (A : Axes E) (M : Masses) (e k : ℝ) :=
  left (landing M (place A M e (e*k))) - right (landing M (place A M e (e*k)))

lemma difference_cont (A : Axes E) (M : Masses) (he : 0 < e) (hk : |e*k| < 1) :
    ContinuousAt (finalDifference A M e) k := by
  have hp : ContinuousAt (fun z => place A M e (e*z)) k :=
    (place_cont A M e).continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hq : ContinuousAt (fun z => landing M (place A M e (e*z))) k :=
    (landing_continuous M (placed A M he hk).1).tendsto.comp hp.tendsto
  exact (hq.snd.fst.sub hq.fst).norm.sub (hq.snd.snd.sub hq.fst).norm

omit [CompleteSpace E] in
lemma placed_tilt (A : Axes E) (M : Masses) (he : 0 < e) (hk : |e*k| < 1) :
    tilt M (place A M e (e*k)) = k := by
  have hh := placed A M he hk
  rw [tilt,hh.2.2.1,hh.2.1,mul_div_cancel_left₀ _ he.ne']

lemma brackets (a b : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k ∈ Icc a b, |e*k| < 1 := by
  have hh : Tendsto (fun e : ℝ => e * (|a|+|b|)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hx.mul_const (|a|+|b|)
  filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds one_pos)] with e he hi k hk
  have hw : |k| ≤ |a|+|b| := by
    rw [abs_le]
    constructor <;> linarith only [hk.1,hk.2,neg_le_abs a,le_abs_self b,abs_nonneg a,abs_nonneg b]
  rw [abs_mul,abs_of_pos (show 0 < e from he)]
  exact (mul_le_mul_of_nonneg_left hw (le_of_lt he)).trans_lt hi

/-- Both outer distance readings at first alignment agree at some release
between the two prescribed slopes. Their equality forces a true binary. -/
theorem binary_exists (A : Axes E) (M : Masses) (hd : 0 < d) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ k ∈ Ioo (switch M-d) (switch M+d),
      triangle (place A M e (e*k)) ∧ ratio M (place A M e (e*k)) = e ∧
      PairHit (landing M (place A M e (e*k))) := by
  let a := switch M-d
  let b := switch M+d
  have hab : a ≤ b := by unfold a b; linarith
  filter_upwards [self_mem_nhdsWithin,uniform_endpoint E M,uniform_sides E M hd,
    brackets a b] with e he ht hs hw
  have hp : 0 < e := he
  have hl := left_mem_Icc.mpr hab
  have hr := right_mem_Icc.mpr hab
  have ha := placed A M hp (hw _ hl)
  have hb := placed A M hp (hw _ hr)
  have hn := (hs _ ha.1 ha.2.1).2 (placed_tilt A M hp (hw _ hl)).le
  have hu := (hs _ hb.1 hb.2.1).1 (placed_tilt A M hp (hw _ hr)).ge
  have hf : finalDifference A M e a < 0 := by
    rw [finalDifference,hn.2.2 (by norm_num)]
    exact sub_neg.mpr (lt_add_of_pos_right _ hn.1.2.1)
  have hg : 0 < finalDifference A M e b := by
    rw [finalDifference,hu.2.1 one_pos]
    exact sub_pos.mpr (lt_add_of_pos_left _ hu.1.2.1)
  have hc : ContinuousOn (finalDifference A M e) (Icc a b) :=
    fun _ hk => (difference_cont A M hp (hw _ hk)).continuousWithinAt
  obtain ⟨k,hk,hz⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ _ from ⟨hf.le,hg.le⟩)
  have hh := placed A M hp (hw _ hk)
  have ho := ht _ hh.1 hh.2.1
  have h₁ : a ≠ k := fun h => hf.ne (h.symm ▸ hz)
  have h₂ : k ≠ b := fun h => hg.ne' (h ▸ hz)
  exact ⟨k,⟨lt_of_le_of_ne hk.1 h₁,lt_of_le_of_ne hk.2 h₂⟩,hh.1,hh.2.1,
    (hit_iff ho.1 ho.2).mpr (sub_eq_zero.mp hz)⟩

end Far

end ThreeBody.Release
