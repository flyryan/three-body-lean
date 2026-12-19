module

public import Chords.Stencil

/-! Gravity scales all the weights together. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable {G : ℝ}

theorem Square.scale (p : Square m x y a b c d) (G : ℝ) :
    Square (fun i => G*m i) x y a b c d :=
  ⟨p.ax,p.ay,p.bx,p.by0,p.cx,p.cy,p.dx,p.dy,
    congrArg (G*·) p.massAC,congrArg (G*·) p.massBD,p.labels⟩

theorem Crown.scale (p : Crown m x y a b c d e f o) (G : ℝ) :
    Crown (fun i => G*m i) x y a b c d e f o :=
  ⟨p.ax,p.ay,p.bx,p.by0,p.cx,p.cy,p.dx,p.dy,p.ex,p.ey,p.fx,p.fy,p.ox,p.oy,
    congrArg (G*·) p.mb,congrArg (G*·) p.mc,congrArg (G*·) p.md,
    congrArg (G*·) p.me,congrArg (G*·) p.mf,by rw [p.mo];ring,p.labels⟩

theorem Design.scale (p : Design m x y a b c) (G : ℝ) :
    Design (fun i => G*m i) x y a b c := by
  refine ⟨p.unique,?_⟩
  rcases p.form with ⟨d,k⟩|⟨d,e,f,o,k⟩
  · exact .inl ⟨d,k.scale G⟩
  exact .inr ⟨d,e,f,o,k.scale G⟩

theorem design_scale (h : G≠0) :
    Design (fun i => G*m i) x y a b c ↔ Design m x y a b c := by
  refine ⟨fun p => ?_,fun p => p.scale G⟩
  simpa only [inv_mul_cancel_left₀ h] using p.scale G⁻¹

end Chords
