module

public import ThreeBody.PhysicalLineup

/-! # The three labeled binary endpoints really are in the theorem -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

/-- Exactly two bodies together. The third remains at positive distance. -/
def Binary (Q : Bodies E) :=
  (Q.1 = Q.2.1 ∧ Q.2.1 ≠ Q.2.2) ∨ (Q.2.1 = Q.2.2 ∧ Q.1 ≠ Q.2.1) ∨
  (Q.1 = Q.2.2 ∧ Q.1 ≠ Q.2.1)

lemma Binary.line {Q : Bodies E} (h : Binary Q) : lineup Q := by
  rcases h with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · exact ⟨rightGap Q,0,1,by simp [leftGap,a],by simp⟩
  · exact ⟨leftGap Q,1,0,by simp,by simp [rightGap,a]⟩
  exact ⟨leftGap Q,1,-1,by simp,by simp [rightGap,leftGap,a]⟩

omit [InnerProductSpace ℝ E] in
lemma Binary.positive {Q : Bodies E} (h : Binary Q) : 0 < sumSq Q := by
  have add₁ : 0 < d12 Q → 0 < sumSq Q :=
    fun hp => add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp (sq_nonneg _)) (sq_nonneg _)
  rcases h with ⟨_,a⟩|⟨_,a⟩|⟨_,a⟩
  · have hp : 0 < d23 Q := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a.symm))
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) hp) (sq_nonneg _)
  · exact add₁ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a.symm)))
  exact add₁ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a.symm)))

omit [InnerProductSpace ℝ E] in
theorem same_pairs {Q R : Bodies E} (hp : 0 < sumSq Q) (hr : 0 < sumSq R)
    (h : sameShape Q R) :
    (Q.1 = Q.2.1 ↔ R.1 = R.2.1) ∧ (Q.2.1 = Q.2.2 ↔ R.2.1 = R.2.2) ∧
      (Q.1 = Q.2.2 ↔ R.1 = R.2.2) := by
  have hh (x y u w : E) (he : ‖y-x‖^2/sumSq Q = ‖w-u‖^2/sumSq R) :
      x = y ↔ u = w := by
    have ha : ‖y-x‖^2/sumSq Q = 0 ↔ ‖w-u‖^2/sumSq R = 0 := by rw [he]
    simpa only [div_eq_zero_iff, hp.ne', hr.ne',or_false,sq_eq_zero_iff,norm_eq_zero,
      sub_eq_zero,eq_comm (a := y) (b := x),eq_comm (a := w) (b := u)] using ha
  exact ⟨hh _ _ _ _ h.1,hh _ _ _ _ h.2.1,hh _ _ _ _ h.2.2⟩

theorem Alignment.binary {Q : Bodies E} (C : Alignment U E) (h : Binary Q) :
    ∃! f, EndsAt U Q f := C.line h.line h.positive

theorem planar_binary (U : Units) {Q : Bodies (EuclideanSpace ℝ (Fin 2))}
    (h : Binary Q) : ∃! f, EndsAt U Q f := (planar U).binary h

theorem spatial_binary (U : Units) {Q : Bodies (EuclideanSpace ℝ (Fin 3))}
    (h : Binary Q) : ∃! f, EndsAt U Q f := (spatial U).binary h

end Uniform

end ThreeBody
