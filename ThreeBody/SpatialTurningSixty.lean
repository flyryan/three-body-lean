module

public import ThreeBody.SpatialTurningPrime

/-! # At most sixty strength pairs away from the special angle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Shape
open Grade (X_left X_right numeral scalar)

lemma oct_deg (c : ℝ) : Grade (oct (const c) X) 3 :=
  (X_right.add (scalar c)).mul ((((numeral 5).mul (scalar c)).sub
    ((numeral 4).mul X_right)).pow 2)

lemma quad_deg (c : ℝ) : Grade (quad (const c) X) 2 :=
  (((numeral 35).mul ((scalar c).pow 2)).sub
    (((numeral 20).mul X_right).mul (scalar c))).sub ((numeral 28).mul (X_right.pow 2))

lemma mix_deg (c : ℝ) : Grade (mix (const c) X) 2 :=
  (((numeral 175).mul ((scalar c).pow 3)).add
    (((numeral 35).mul ((scalar c).pow 2)).mul X_right)).sub
      (((numeral 248).mul (scalar c)).mul (X_right.pow 2))

lemma affine (d e : ℝ) : Grade (const d+const e*C X) 1 :=
  (scalar d).add ((scalar e).mul X_left)

lemma p_grade (l c d e k f : ℝ) : Grade (P l c d e k f) 5 :=
  ((((scalar l).mul (oct_deg c)).add (((numeral 27).mul X_left).mul
    ((affine d e).pow 2))).mul (quad_deg c)).sub ((((numeral 9).mul X_left).mul
    (affine k f)).mul (oct_deg c))

lemma blend_grade (l c d e k f : ℝ) :
    Grade (blend (const l) (const c) (const d) (const e) (const k) (const f) (C X) X) 3 :=
  ((numeral 7).mul ((((numeral 4).mul (scalar l)).mul (oct_deg c)).add
    (((numeral 27).mul X_left).mul ((affine d e).pow 2)))).add
      (((numeral 4).mul X_right).mul ((((numeral 3).mul (scalar l)).mul (quad_deg c)).add
        (((numeral 9).mul X_left).mul (affine k f))))

lemma q_grade (l c d e k f : ℝ) : Grade (Q l c d e k f) 12 :=
  (((numeral 4).mul (X_right.pow 3)).mul ((blend_grade l c d e k f).pow 3)).sub
    ((((numeral 81).mul (X_left.pow 3)).mul ((X_left.sub X_right).pow 2)).mul
      ((mix_deg c).pow 3))

theorem count (hl : l≠0) (hc : c≠0) (d e k f : ℝ) :
    Limits (fun p : ℝ × ℝ => Candidate l c d e k f p.1 p.2) 60 := by
  have he := resultant_ne_zero _ _ (coprime hl hc d e k f)
  rw [p_deg hl,q_deg hl] at he
  apply (count_pairs (p_grade l c d e k f) (q_grade l c d e k f) (by decide) he).weaken
    (by decide)
  rintro ⟨g,r⟩ h
  rw [p_at,q_at]
  exact ⟨h.one,h.two⟩

end Shape

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
