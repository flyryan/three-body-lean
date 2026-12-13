module

public import ThreeBody.TiltOutcome
public import ThreeBody.LineLabels

/-! # Both orientations of the close pair -/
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

open Relabel (reverse)

omit [InnerProductSpace ℝ E] in
lemma flip_x (Q : Bodies E) : x (Relabel.flip Q) = -x Q := by simp [x,Relabel.flip,rightGap]
lemma flip_y (M : Masses) (Q : Bodies E) : y (reverse M) (Relabel.flip Q) = y M Q := by
  rw [y,flip_x,y]
  simp only [Relabel.flip,reverse]
  unfold x rightGap
  module

lemma flip_strength (M : Masses) : strength (reverse M) = strength M := by
  simp only [strength,combined,reverse,add_comm]

lemma flip_radius (M : Masses) (Q : Bodies E) : radius (reverse M) (Relabel.flip Q) = radius M Q := by
  rw [radius,flip_y,radius]
  simp only [combined,reverse,add_comm]

lemma flip_cosine (M : Masses) (Q : Bodies E) : cosine (reverse M) (Relabel.flip Q) = -cosine M Q := by
  rw [cosine,flip_y,flip_x,norm_neg,inner_neg_left,neg_div,cosine]

lemma flip_ratio (M : Masses) (Q : Bodies E) : ratio (reverse M) (Relabel.flip Q) = ratio M Q := by
  rw [ratio,flip_x,norm_neg,flip_radius,ratio]

lemma flip_first (H : FirstContact M T q v) :
    FirstContact (reverse M) T (fun t => Relabel.flip (q t)) (fun t => Relabel.flip (v t)) := by
  refine ⟨⟨H.time,by rw [H.rest];rfl,H.continuous.fst.prodMk
    (H.continuous.snd.snd.prodMk H.continuous.snd.fst),fun _ ht => Relabel.flip_rank
      (H.rank _ ht),?_,?_⟩,?_⟩
  · intro t ht
    have hh := H.speed t ht
    exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)
  · intro t ht
    rw [← Relabel.flip_accel]
    have hh := H.newton t ht
    exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)
  exact (line_iff _).mpr (fun h => (line_iff _).mp H.line (Relabel.flip_rank h))

variable [CompleteSpace E] {Z : ι → Bodies E}

lemma flip_end (M : Masses) (hq : triangle Q) :
    landing (reverse M) (Relabel.flip Q) = Relabel.flip (landing M Q) ∧
      scaledTime (reverse M) (Relabel.flip Q) = scaledTime M Q := by
  obtain ⟨q,v,h₀,H,hf⟩ := landing_spec M hq
  have h₁ := (flip_first H).end_eq
  have h₂ := (flip_first H).time_eq
  simp only [h₀,hf] at h₁ h₂
  exact ⟨h₁,by rw [scaledTime,flip_x,norm_neg,← h₂,scaledTime]⟩

lemma flip_remaining (M : Masses) (hq : triangle Q) :
    remaining (reverse M) (Relabel.flip Q) = remaining M Q := by
  rw [remaining,(flip_end M hq).1,flip_x,flip_x,norm_neg,norm_neg,remaining]

theorem obtuse (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) (hp : c ∈ Ioo (-1:ℝ) 0) :
    Outcome L M Z c := by
  have hC : Tendsto (fun i => cosine (reverse M) (Relabel.flip (Z i))) L (𝓝 (-c)) := by
    simp only [flip_cosine]; exact hc.neg
  have hε : Tendsto (fun i => ratio (reverse M) (Relabel.flip (Z i))) L (𝓝 0) := by
    simp only [flip_ratio]; exact he
  have A := acute (reverse M) (fun i => Relabel.flip_rank (hz i)) hε hC
    ⟨neg_pos.mpr hp.2,neg_lt.mp hp.1⟩
  have ht (i) := (flip_end M (hz i)).2
  have hg (i) := flip_remaining M (hz i)
  have hd : distant (reverse M) = distant M := rfl
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [A.order] with i hi
    rw [(flip_end M (hz i)).1,flip_cosine,neg_mul_neg,abs_neg] at hi
    exact ⟨ordinary_flip hi.1,hi.2⟩
  · simpa only [hg,flip_ratio,gapFactor,amplitude,hd,flip_strength,neg_sq,abs_neg] using A.gap
  · simpa only [ht,freeFall,flip_strength] using A.duration
  simpa only [ht,freeFall,flip_strength,timeFactor,flip_ratio,neg_sq,hd] using A.shift

/-- The angle can vary along the family. All lengths, including the inner pair
separation, may also vary. No symmetry or equal masses are required. -/
theorem oblique (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) (hp : |c| ∈ Ioo (0:ℝ) 1) :
    Outcome L M Z c := by
  rcases (abs_pos.mp hp.1).lt_or_gt with hn|hn
  · exact obtuse M hz he hc ⟨(abs_lt.mp hp.2).1,hn⟩
  exact acute M hz he hc ⟨hn,(abs_lt.mp hp.2).2⟩

end Far

end ThreeBody.Release
