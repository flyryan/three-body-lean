module

public import ThreeBody.TriangleScore

/-! # A test for direct collapse independent of energy and masses -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
open Round

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V Z : Bodies E} {b : E} {M : Masses} {T : ℝ}

namespace Gaps
variable (F : Gaps)

lemma shape_y (Q : Bodies E) : (F.project Q).2 =
    (-F.d*F.b) • leftGap Q + (F.d*F.a) • rightGap Q := by
  unfold project y
  dsimp
  module

lemma shape_sides (Q : Bodies E) :
    Round.gram (F.project Q).1 (F.project Q).2 =
      change F.A F.B (-F.d*F.b) (F.d*F.a) (sides Q) := by
  rw [F.shape_y,← show F.A • leftGap Q + F.B • rightGap Q = (F.project Q).1 from rfl]
  exact gram_change _ _ _ _ _ _

lemma shape_jet (Q V : Bodies E) :
    variation (F.project Q).1 (F.project Q).2 (F.project V).1 (F.project V).2 =
      change F.A F.B (-F.d*F.b) (F.d*F.a) (jet Q V) := by
  rw [F.shape_y,F.shape_y V]
  exact variation_change _ _ _ _ _ _ _ _

theorem gain_eq (he : Uniform.equilateral Z) (Q V : Bodies E) :
    numerator (Round.gram (F.project Q).1 (F.project Q).2)
      (variation (F.project Q).1 (F.project Q).2 (F.project V).1 (F.project V).2)
      (Round.gram (F.project Z).1 (F.project Z).2) =
      F.d^4 * (Uniform.d12 Z * gain Q V) := by
  rw [F.shape_sides,F.shape_sides,F.shape_jet,numerator_change,model_factor he]
  rw [show F.A*(F.d*F.a)-F.B*(-F.d*F.b) = F.d by linear_combination F.d*F.normal]

end Gaps

lemma Flight.gain_eq {F : Gaps} {P : Path E}
    (H : Flight F.frame T P) (he : Uniform.equilateral Z)
    (hx : P.x T = (F.project Q).1) (hy : P.y T = (F.project Q).2)
    (hv : (F.project V) = (-P.v T,-P.w T)) :
    F.d^4 * (Uniform.d12 Z * gain Q V) =
      2*P.detGram T * P.drift (F.project Z).1 (F.project Z).2 T := by
  rw [← F.gain_eq he,← hx,← hy,hv,H.end_rep.1,H.end_rep.2]
  dsimp
  rw [numerator_tensor,H.radial_form]
  rfl

theorem Collapse.shape_test (H : Collapse M Q b T V) (hq : triangle Q)
    (hn : ¬Uniform.equilateral Q) : 0 < gain Q V := by
  obtain ⟨Z,hz,he⟩ := hq.equilateral_exists
  have hz' : 0 < Uniform.d12 Z := by
    have hh := Uniform.sum_pos hz
    unfold Uniform.sumSq at hh
    linarith only [hh,he.1,he.2]
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,G,hx,hy,hv⟩ := H.project h
  have hd : 0 < P.drift (F.project Z).1 (F.project Z).2 T := by
    by_contra! hh
    have ht := (G.drift_terminal (Sundman.best h hz he) hh).2
    apply hn
    apply (Sundman.minimum_iff M (Sundman.ordinary_triangle M hq)).mp
    rw [Sundman.at_equilateral M (Sundman.ordinary_triangle M hz) he,
      M.binding_eq h,M.binding_eq h Z,M.spread_eq h,M.spread_eq h Z,← hx,← hy]
    exact ht
  have ha := mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) G.end_rank) hd
  rw [← G.gain_eq he hx hy hv] at ha
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ha (by positivity)) hz'.le

end ThreeBody
