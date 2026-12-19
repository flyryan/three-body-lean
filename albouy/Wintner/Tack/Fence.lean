module

public import Tack.Triangle

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

/-- Consider a maximum oblique slope with all heights nonzero and at least three levels. -/
structure Fence (m X Y : Label→ℝ) (g : ℝ) : Prop extends Diagram m X Y, Top X Y g where
  nz : ∀ i,Y i≠0
  spare : ∀ i, ∃ j,Y i≠Y j ∧ ¬Edge X Y g i j

lemma build_fence (D : Diagram m X Y) (z : ∀ i,Y i≠0) (h : Top X Y g)
    (e : Y a≠Y b) (f : Y a≠Y c) (k : Y b≠Y c) : Fence m X Y g where
  toDiagram := D
  toTop := h
  nz := z
  spare l := by
    by_contra! u
    apply different (g:=g) D e f k
    intro i j t
    obtain ⟨o,p,_⟩ := D.descend _ ⟨i,j,t,rfl⟩ _ (z l)
    exact ⟨t,p.2.symm.trans (u o p.1).2⟩

namespace Fence
variable (H : Fence m X Y g)
include H

lemma neighbor (i : Label) : ∃ j,Edge X Y g i j ∧ 0<Y i*(Y i-Y j) :=
  H.descend _ H.acts _ (H.nz i)

lemma limit (l : All a b c d) (e : Edge X Y g a b) (f : Edge X Y g a c) :
    Y a≠Y d ∧ ¬Edge X Y g a d := by
  obtain ⟨j,r,s⟩ := H.spare a
  rcases l.cases j with t|t|t|t <;> subst j
  · exact (r rfl).elim
  · exact (s e).elim
  · exact (s f).elim
  exact ⟨r,s⟩

lemma triangle (e : Edge X Y g a b) (f : Edge X Y g a c) (u : Edge X Y g b c) : False := by
  obtain ⟨d,l⟩ := All.complete (show a≠b from fun t=>e.1 (congrArg Y t))
    (fun t=>f.1 (congrArg Y t)) (fun t=>u.1 (congrArg Y t))
  obtain ⟨j,p,_⟩ := H.neighbor d
  rcases l.cases j with t|t|t|t <;> subst j
  · exact (H.limit l e f).2 p.rev
  · exact (H.limit l.first e.rev u).2 p.rev
  · exact (H.limit l.mid.first f.rev u.rev).2 p.rev
  exact p.1 rfl

lemma skip (i : Y a<Y b) (j : Y b<Y c) : ¬Edge X Y g a c := by
  intro h
  obtain ⟨p,q⟩ := H.between i j h
  exact H.triangle p h q
end Fence

end Tack
