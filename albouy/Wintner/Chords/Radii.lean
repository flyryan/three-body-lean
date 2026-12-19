module

public import Chords.HexForce

/-! Sum the seven force contributions in coordinates centered at O. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable {X : Row ι ℝ}

theorem Crown.offsets (p : Crown m x y a b c d e f o) (g : Model X a b c x y) :
    X b-X o=(X a-X o)+(X c-X o) ∧ X d-X o= -(X c-X o) ∧
      X e-X o= -(X a-X o) ∧ X f-X o= -((X a-X o)+(X c-X o)) := by
  have ob := g o
  rw [p.ox,p.oy,one_smul,one_smul] at ob
  have h : X o=X a+X c-X b := (sub_eq_iff_eq_add.mp ob).trans (by abel)
  have hd := sub_eq_iff_eq_add.mp (g d)
  have he := sub_eq_iff_eq_add.mp (g e)
  have hf := sub_eq_iff_eq_add.mp (g f)
  rw [p.dx,p.dy,one_smul,two_smul] at hd
  rw [p.ex,p.ey,one_smul,two_smul] at he
  rw [p.fx,p.fy,two_smul,two_smul] at hf
  rw [h,hd,he,hf]
  exact ⟨by abel,by abel,by abel,by abel⟩

variable [Fintype ι]

theorem Crown.force (p : Crown m x y a b c d e f o) (g : Model X a b c x y) (i) :
    Four.force m X i = m a • ringForce (X a-X o) (X c-X o) (X i-X o) := by
  obtain ⟨hb,hd,he,hf⟩ := p.offsets g
  have eq : Four.force m X i = ∑ j,m j • arrow ((X j-X o)-(X i-X o)) := by
    unfold Four.force
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_sub_sub_cancel_right,arrow,smul_smul]
  rw [eq,p.sum,sub_self,zero_sub,hb,hd,he,hf,p.mb,p.mc,p.md,p.me,p.mf,p.mo,ringForce]
  simp only [smul_add,smul_smul]
  module

theorem Crown.balance (p : Crown m x y a b c d e f o) (g : Model X a b c x y) :
    Four.force m X b=Four.force m X a + Four.force m X c := by
  rw [p.force g b,p.force g a,p.force g c,(p.offsets g).1,ringForce.balance,smul_add]

end Chords
