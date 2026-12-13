module

public import ThreeBody.BrakeContact

/-! # Translating the terminal comparison to the three measured distances -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

/-- Labelled distances in the same units, including any zero distances. -/
def SameDistances (Q V : Bodies E) :=
  ‖leftGap Q‖ = ‖leftGap V‖ ∧ ‖rightGap Q‖ = ‖rightGap V‖ ∧
    ‖Q.2.2-Q.1‖ = ‖V.2.2-V.1‖

omit [InnerProductSpace ℝ E] in
lemma SameDistances.symm (h : SameDistances Q V) : SameDistances V Q :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma SameDistances.gram (h : SameDistances Q V) : Round.sides Q = Round.sides V := by
  obtain ⟨ha,hb,hc⟩ := h
  have hd := congrArg (fun r : ℝ => r^2) hc
  rw [← gap_sum,← gap_sum,norm_add_sq_real,norm_add_sq_real,ha,hb] at hd
  simp only [Round.sides,Round.gram,Form.mk.injEq,ha,hb]
  exact ⟨trivial,by linarith only [hd],trivial⟩

theorem SameDistances.matching (h : SameDistances (q T) (p S)) (F : Gaps)
    (v w : ℝ → Bodies E) : Brake.Match (massColumns F q v) T (massColumns F p w) S := by
  have hh : Round.gram (F.project (q T)).1 (F.project (q T)).2 =
      Round.gram (F.project (p S)).1 (F.project (p S)).2 := by
    rw [F.shape_sides,F.shape_sides,h.gram]
  simp only [Round.gram,Form.mk.injEq] at hh
  intro R
  simp only [massColumns,Form.Q,hh.1,hh.2.1,hh.2.2]

theorem measured (F : Gaps) (Q : Bodies E) :
    ‖leftGap Q‖ = F.a*F.frame.sep (F.project Q).1 (F.project Q).2 0 ∧
    ‖rightGap Q‖ = F.b*F.frame.sep (F.project Q).1 (F.project Q).2 1 ∧
    ‖Q.2.2-Q.1‖ = (F.a+F.b)*F.frame.sep (F.project Q).1 (F.project Q).2 2 := by
  have ha : F.u (F.project Q).1 (F.project Q).2 = leftGap Q := F.ux _ _
  have hb : F.w (F.project Q).1 (F.project Q).2 = rightGap Q := F.wx _ _
  have hc := F.uw (F.project Q).1 (F.project Q).2
  rw [ha,hb,gap_sum] at hc
  constructor
  · rw [← ha]
    exact Gaps.separation F.ha F.l _ _
  constructor
  · rw [← hb]
    exact Gaps.separation F.hb F.j _ _
  rw [hc]
  exact Gaps.separation (add_pos F.ha F.hb) (F.l+F.j) _ _

theorem distances_of_columns (F : Gaps) (Q V : Bodies E)
    (h : ∀ i, F.frame.sep (F.project V).1 (F.project V).2 i =
      F.frame.sep (F.project Q).1 (F.project Q).2 i) : SameDistances Q V := by
  obtain ⟨ha,hb,hc⟩ := measured F Q
  obtain ⟨ha',hb',hc'⟩ := measured F V
  rw [SameDistances,ha,hb,hc,ha',hb',hc',h,h,h]
  exact ⟨rfl,rfl,rfl⟩

end ThreeBody.Release
