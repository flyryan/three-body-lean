module

public import ThreeBody.NearStart

/-! # A lower time limit for every release, from the smallest initial gap -/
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

theorem Contact.initial_delay (H : Contact M T q v) (hl : lineup (q T))
    (hd : 0 < d) (hs : SeparatedBy (2*d) (distances (q 0))) :
    d^3/(M.G*M.total) ≤ T^2 := by
  by_contra! hu
  have ha := H.early hd hs hu
  have hz := H.transverse hl hd (fun s h => ha s (Ico_subset_Icc_self h))
  have hm := (lt_div_iff₀ (mul_pos M.grav M.total_pos)).mp hu
  simp only [rateCap] at hz
  field_simp at hz
  linarith only [hz,hm]

def minimumTime (M : Masses) (h : ℝ) := √((gapBound M h/2)^3/(M.G*M.total))

lemma minimumTime_pos (M : Masses) (hh : 0 < h) : 0 < minimumTime M h :=
  sqrt_pos_of_pos (div_pos (pow_pos (half_pos (gapBound_pos M hh)) _) (mul_pos M.grav M.total_pos))

theorem Contact.time_floor (H : Contact M T q v) (hl : lineup (q T))
    (hh : 0 < h) (he : M.binding (q 0) = h) : minimumTime M h ≤ T := by
  have hi := gaps_by_binding (H.rank _ (left_mem_Ico.mpr H.time)) hh he.le
  apply Real.sqrt_le_iff.mpr
  exact ⟨H.time.le,H.initial_delay hl (half_pos (gapBound_pos M hh)) (hi.mono (by linarith))⟩

end ThreeBody.Release
