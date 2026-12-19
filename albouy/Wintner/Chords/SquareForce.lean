module

public import Chords.Reflect

/-! The center, if present, has zero acceleration. Opposite accelerations cancel. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable [Fintype ι] {X : Row ι ℝ}

theorem Square.closed (p : Square m x y a b c d) (h : Unique x y)
    (g : Model X a b c x y) : Model (force m X) a b c x y := by
  obtain ⟨σ,l⟩ := p.opposite h
  let Z := force m X
  have ac : Z c= -Z a := by
    have r := l.apply (i:=a) (j:=c) h (by rw [p.cx,p.ax,zero_add]) (by rw [p.cy,p.ay,add_zero])
    exact r ▸ l.forces g a
  have bd : Z d= -Z b := by
    have r := l.apply (i:=b) (j:=d) h (by rw [p.dx,p.bx,add_zero]) (by rw [p.dy,p.by0,add_zero])
    exact r ▸ l.forces g b
  change Model Z a b c x y
  intro i
  rcases p.labels i with rfl|rfl|rfl|rfl|⟨u,v⟩
  · rw [p.ax,p.ay,one_smul,zero_smul,add_zero]
  · rw [p.bx,p.by0,zero_smul,zero_smul,add_zero,sub_self]
  · rw [p.cx,p.cy,zero_smul,one_smul,zero_add]
  · rw [p.dx,p.dy,bd,ac,one_smul,one_smul];abel
  have fix := l.apply (i:=i) (j:=i) h (by rw [u];norm_num) (by rw [v];norm_num)
  have opp : Z i= -Z i := (congrArg Z fix.symm).trans (l.forces g i)
  have zi : Z i=0 := by
    have sum : (2:ℝ) • Z i = 0 := by rw [two_smul,←sub_neg_eq_add,←opp,sub_self]
    exact (smul_eq_zero.mp sum).resolve_left two_ne_zero
  rw [u,v,zi,ac]
  module

end Chords
