module

public import ThreeBody.SpatialTurningPadding

/-! # Counting pairs at vanishing quadrupole reading -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero
open Grade (X_left X_right numeral scalar)
open Shape (affine)

lemma p_grade (l d e k f : ℝ) : Grade (P l d e k f) 3 :=
  ((((numeral 112).mul (scalar l)).mul (X_right.pow 3)).add
    (((numeral 36).mul (X_left.mul (affine k f))).mul X_right)).add
      ((numeral 189).mul (X_left.mul ((affine d e).pow 2)))

lemma q_grade (l k f : ℝ) : Grade (Q l k f) 8 :=
  ((numeral 4).mul (((((numeral 84).neg.mul (scalar l)).mul (X_right.pow 2)).add
    ((numeral 9).mul (X_left.mul (affine k f)))).pow 3)).add
      (((((numeral 81).mul ((numeral 28).pow 3)).mul (X_left.pow 3)).mul
        ((X_left.sub X_right).pow 2)).mul (X_right.pow 3))

theorem regular (hl : l≠0) (hd : d≠0 ∨ k≠0) (e f : ℝ) :
    Limits (fun z : ℝ × ℝ => Candidate l 0 d e k f z.1 z.2) 24 := by
  obtain ⟨g,hg⟩ := specialize hl hd e f
  apply (count_pairs (p_grade l d e k f) (q_grade l k f) (by decide) (nonzero hl hg)).weaken
    (by decide)
  rintro ⟨u,v⟩ h
  rw [at_P,at_Q]
  simpa [small,large,p,q] using And.intro (first h) (second h)

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
