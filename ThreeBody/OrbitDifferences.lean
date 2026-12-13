module

public import ThreeBody.OrbitPatch

/-! # The angular comparison retains the leading restoring term -/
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

namespace Chart
variable (M : Masses)

namespace Patch
variable {M : Masses} {U : Set Point} (N : Patch M k U) {P Q : Point}
include N

lemma differences (hp : P ∈ U) (hq : Q ∈ U) (hd : dist P Q ≤ d) :
    |f M P - f M Q| ≤ k*d ∧ |sn P - sn Q| ≤ k*d ∧
    |angularTerm M P - angularTerm M Q| ≤ k*d ∧ |W M P - W M Q| ≤ k*d ∧
    |slope M P - slope M Q| ≤ k*d ∧ |bias M P - bias M Q| ≤ k*d := by
  have h := (N.lip _ hp _ hq).trans (mul_le_mul_of_nonneg_left hd N.positive.le)
  simpa only [values,Prod.dist_eq,max_le_iff,Real.dist_eq] using h

theorem change (hp : P ∈ U) (hq : Q ∈ U) (hd : dist P Q ≤ d)
    (he : gap P = gap Q) (hc : |C P-C Q| ≤ d) :
    |g M P * sn P - g M Q * sn Q - 3*distant M*(C P-C Q)| ≤ distant M * d := by
  have hn := dist_nonneg.trans hd
  obtain ⟨_,_,_,_,hs,hb⟩ := N.differences hp hq hd
  have hi : g M P * sn P - g M Q * sn Q - 3*distant M*(C P-C Q) =
      (slope M P - 3*distant M) * (C P-C Q) +
      ((slope M P-slope M Q)*C Q + (bias M P-bias M Q)*gap Q) := by
    rw [split,split,he]
    ring
  rw [hi]
  refine (abs_add_le _ _).trans ?_
  have h₁ := mul_le_mul (N.first P hp) hc (abs_nonneg _) (half_pos (distant_pos M)).le
  have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg (C Q))
  have h₃ := mul_le_mul_of_nonneg_right hb (abs_nonneg (gap Q))
  have h₄ := mul_le_mul_of_nonneg_right (N.second Q hq) hn
  have h₅ := abs_add_le ((slope M P-slope M Q)*C Q) ((bias M P-bias M Q)*gap Q)
  rw [abs_mul,abs_mul] at h₅
  rw [abs_mul]
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Patch

end Chart

end Far

end ThreeBody.Release
