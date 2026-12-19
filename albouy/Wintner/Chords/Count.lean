module

public import Chords.Reflect

/-! Only four, five or seven bodies can occur. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


theorem Crown.distinct (p : Crown m x y a b c d e f o) :
    [a,b,c,d,e,f,o].Nodup := by
  apply List.Nodup.of_map (fun i => x i+3*y i)
  norm_num [p.ax,p.bx,p.cx,p.dx,p.ex,p.fx,p.ox,p.ay,p.by0,p.cy,p.dy,p.ey,p.fy,p.oy]

variable [Fintype ι]

theorem Crown.whole [DecidableEq ι] (p : Crown m x y a b c d e f o) :
    [a,b,c,d,e,f,o].toFinset=Finset.univ := by
  ext i
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
    Finset.mem_univ,iff_true]
  exact p.labels i

theorem Crown.sum (p : Crown m x y a b c d e f o) {A : Type} [AddCommMonoid A] (g : ι→A) :
    ∑ i,g i = g a + (g b + (g c + (g d + (g e + (g f + g o))))) := by
  classical
  rw [← p.whole,List.sum_toFinset g p.distinct]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem Crown.card (p : Crown m x y a b c d e f o) : Fintype.card ι=7 := by
  classical
  rw [←Finset.card_univ,←p.whole,List.toFinset_card_of_nodup p.distinct]
  rfl

theorem Square.card (p : Square m x y a b c d) (g : Unique x y) :
    Fintype.card ι=4 ∨ Fintype.card ι=5 := by
  classical
  by_cases h : ∃ o,x o=1/2 ∧ y o=1/2
  · obtain ⟨o,u,v⟩ := h
    have hit : [a,b,c,d,o].toFinset=Finset.univ := by
      ext i
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
        Finset.mem_univ,iff_true]
      exact (p.labels i).imp_right fun p => p.imp_right fun p =>
        p.imp_right fun p => p.imp_right fun e =>
          g (e.1.trans u.symm) (e.2.trans v.symm)
    have nd : [a,b,c,d,o].Nodup := by
      apply List.Nodup.of_map (fun i => x i+3*y i)
      norm_num [p.ax,p.ay,p.bx,p.by0,p.cx,p.cy,p.dx,p.dy,u,v]
    right
    rw [←Finset.card_univ,←hit,List.toFinset_card_of_nodup nd]
    rfl
  have hit : [a,b,c,d].toFinset=Finset.univ := by
    ext i
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
      Finset.mem_univ,iff_true]
    exact (p.labels i).imp_right fun p => p.imp_right fun p =>
      p.imp_right fun p => p.resolve_right (fun w => h ⟨i,w⟩)
  have nd : [a,b,c,d].Nodup := by
    apply List.Nodup.of_map (fun i => x i+3*y i)
    norm_num [p.ax,p.ay,p.bx,p.by0,p.cx,p.cy,p.dx,p.dy]
  left
  rw [←Finset.card_univ,←hit,List.toFinset_card_of_nodup nd]
  rfl

theorem Design.card (p : Design m x y a b c) :
    (Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7 := by
  rcases p.form with ⟨d,h⟩|⟨d,e,f,o,h⟩
  · exact .inl (h.card p.unique)
  exact .inr h.card

end Chords
