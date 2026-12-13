module

public import ThreeBody.TiltControl

/-! # A family of oblique physical releases satisfies the comparison hypotheses -/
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

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

omit H in
lemma sine_limit (hc : Tendsto (fun i => cosine M ((D i).q 0)) L (𝓝 c)) :
    Tendsto (fun i => sine M ((D i).q 0)) L (𝓝 √(1-c^2)) := by
  apply ((hc.pow 2).const_sub 1).sqrt.congr
  intro i
  rw [show 1 - cosine M ((D i).q 0)^2 = sine M ((D i).q 0)^2 by
    linarith only [angle M (D i).start], Real.sqrt_sq (sine_pos M (D i).start).le]

lemma tracks [CompleteSpace E] :
    ∀ᶠ i in L, Oblique.Law (D i).track (strength M) ∧ Oblique.Control (D i).track (cap M) ∧
      (D i).track.T ≤ durationCap M := by
  filter_upwards [H.clear,H.control,H.duration.eventually (gt_mem_nhds (lt_add_one _))]
    with i hh ha ht
  exact ⟨(D i).law hh,ha,
    (D i).first.toContact.time_lt.le.trans (show timeBound M (D i).h₀ < durationCap M from ht).le⟩

lemma family [CompleteSpace E] (hc : Tendsto (fun i => cosine M ((D i).q 0)) L (𝓝 c))
    (hp : c ∈ Ioo (0:ℝ) 1) :
    Oblique.Family L (fun i => (D i).track) (strength M) (distant M)
      (cap M) (durationCap M) c (√(1-c^2)) := by
  have hh : 0 < 1-c^2 := by nlinarith only [hp.1,hp.2]
  exact ⟨strength_pos M,distant_pos M,one_pos.trans_le (cap_bounds M).2.2.2,hp,sqrt_pos.mpr hh,
    by rw [sq_sqrt hh.le]; ring,H.tracks,H.thin,hc,sine_limit hc,H.close⟩

theorem ordinary [CompleteSpace E] (hc : Tendsto (fun i => cosine M ((D i).q 0)) L (𝓝 c))
    (hp : c ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ i in L, Sundman.ordinary ((D i).q (D i).T) ∧ cosine M ((D i).q (D i).T) = 1 := by
  filter_upwards [H.clear,(H.family hc hp).aligned] with i hi hh
  exact ⟨(D i).end_regular hi hh.1,hh.2⟩

end Remote

end Far

end ThreeBody.Release
