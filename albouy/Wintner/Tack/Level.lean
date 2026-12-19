module

public import Tack.Low
public import Tack.Sort
public import Tack.Frames

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

theorem Diagram.at_zero (D : Diagram m X Y) (z : ∃ l,Y l=0) : Frame m Y := by
  obtain ⟨l,r⟩:=z
  obtain ⟨i,j,g,e,u,t⟩ := nonempty_edge D r
  obtain ⟨a,b,c,d,q,w,h,p,v⟩ := rearrange _ D.varied
  obtain ⟨G,H⟩ := D.signs q w h p v
  have n := axis D e u t
  have A := n a G.ne
  have B := n d H.ne'
  have cl (l : Label) (la : a≠l) (ld : l≠d) : Y l=0 := by
    by_contra y
    have F := n l y
    rcases lt_or_gt_of_ne y with r|r
    · have s := F.2.symm.trans A.2
      rw [abs_of_neg r, abs_of_neg G] at s
      exact la (D.separate _ _ (A.1.symm.trans F.1) (by linarith))
    have s := F.2.symm.trans B.2
    rw [abs_of_pos r, abs_of_pos H] at s
    exact ld (D.separate _ _ (F.1.symm.trans B.1) s)
  have W := cl b q.ij q.jl
  have V := cl c q.ik q.kl
  have y : Y a= -Y d := by
    have s := A.2.symm.trans B.2
    rw [abs_of_neg G,abs_of_pos H] at s
    linarith
  have R := D.mean
  rw [q.sum,y,W,V] at R
  have F : m a=m d := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (m a-m d)*Y d=0 by linear_combination -R)).resolve_right H.ne'
  exact turn D q.last.mid F G.ne y W V

end Tack
