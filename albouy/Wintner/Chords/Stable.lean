module

public import Chords.Radii
public import Chords.SquareForce
public import Chords.Rebuild

/-! Every design is invariant under Newtonian evolution. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable [Fintype ι] {X : Row ι ℝ}

theorem Crown.closed (p : Crown m x y a b c d e f o) (h : Unique x y)
    (g : Model X a b c x y) : Model (Four.force m X) a b c x y := by
  obtain ⟨σ,l⟩ := p.opposite h
  let Z := Four.force m X
  have ae : Z e= -Z a := by
    have r := l.apply (i:=a) (j:=e) h (by rw [p.ex,p.ax];norm_num) (by rw [p.ey,p.ay,add_zero])
    exact r ▸ l.forces g a
  have cd : Z d= -Z c := by
    have r := l.apply (i:=c) (j:=d) h (by rw [p.dx,p.cx,add_zero]) (by rw [p.dy,p.cy];norm_num)
    exact r ▸ l.forces g c
  have bf : Z f= -Z b := by
    have r := l.apply (i:=b) (j:=f) h (by rw [p.fx,p.bx,add_zero]) (by rw [p.fy,p.by0,add_zero])
    exact r ▸ l.forces g b
  have fix := l.apply (i:=o) (j:=o) h (by rw [p.ox];norm_num) (by rw [p.oy];norm_num)
  have opp : Z o= -Z o := (congrArg Z fix.symm).trans (l.forces g o)
  have zo : Z o=0 := by
    have sum : (2:ℝ) • Z o = 0 := by rw [two_smul,←sub_neg_eq_add,←opp,sub_self]
    exact (smul_eq_zero.mp sum).resolve_left two_ne_zero
  have zb : Z b=Z a+Z c := p.balance g
  change Model Z a b c x y
  intro i
  rcases p.labels i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [p.ax,p.ay,one_smul,zero_smul,add_zero]
  · rw [p.bx,p.by0,zero_smul,zero_smul,add_zero,sub_self]
  · rw [p.cx,p.cy,zero_smul,one_smul,zero_add]
  · rw [p.dx,p.dy,cd,zb,one_smul,two_smul];abel
  · rw [p.ex,p.ey,ae,zb,one_smul,two_smul];abel
  · rw [p.fx,p.fy,bf,zb,two_smul,two_smul];abel
  rw [p.ox,p.oy,zo,zb,one_smul,one_smul];abel

theorem Design.closed (p : Design m x y a b c)
    (g : Model X a b c x y) : Model (force m X) a b c x y := by
  rcases p.form with ⟨d,k⟩|⟨d,e,f,o,k⟩
  · exact k.closed p.unique g
  exact k.closed p.unique g

theorem Design.propagate (p : Design m x y a b c)
    (s : Four.Physical m I q v) (hu : u ∈ I)
    (hq : Model (q u) a b c x y) (hv : Model (v u) a b c x y) :
    ∀ t∈I,Model (q t) a b c x y ∧ Model (v t) a b c x y :=
  p.keep (fun _ g => p.closed g) s hu hq hv

end Chords
