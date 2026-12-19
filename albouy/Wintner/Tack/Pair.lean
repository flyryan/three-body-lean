module

public import Tack.CornerEdge
public import Tack.Frames

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma Top.sole (p : Top X Y g) (D : Diagram m X Y) (l : All a b c d)
    (v : Y a=Y b) (t : Y c=Y d) (u : Edge X Y g a c) :
    ∀ i,Edge X Y g a i → i=c := by
  intro i e
  rcases l.cases i with h|h|h|h <;> subst i
  · exact (e.1 rfl).elim
  · exact (e.1 v).elim
  · rfl
  exact (apart D p l v t u e).elim

lemma paired (D : Diagram m X Y) (p : Top X Y g) (z : ∀ j,Y j≠0)
    (l : All a b c d) (v : Y a=Y b) (t : Y c=Y d) (u : Edge X Y g a c) : Frame m Y := by
  obtain ⟨i,e,_⟩ := D.descend _ p.acts _ (z b)
  have F : Edge X Y g b d := by
    rcases l.cases i with h|h|h|h <;> subst i
    · exact (e.1 v.symm).elim
    · exact (e.1 rfl).elim
    · exact (apart D p l.roll.roll t v u.rev e.rev).elim
    exact e
  have r := D.fair _ _ _ _ _ v t (z _) u F (p.sole D l v t u)
    (p.sole D l.first.last v.symm t.symm F)
  have s := D.fair _ _ _ _ _ t v (z _) u.rev F.rev (p.sole D l.roll.roll t v u.rev)
    (p.sole D l.roll.roll.first.last t.symm v.symm F.rev)
  exact reflect D l s r v t u.1

lemma two (D : Diagram m X Y) (p : Top X Y g) (z : ∀ j,Y j≠0)
    (l : All a b c d) (v : Y a=Y b) (t : Y c=Y d) : Frame m Y := by
  obtain ⟨i,e,_⟩ := D.descend _ p.acts _ (z a)
  rcases l.cases i with h|h|h|h <;> subst i
  · exact (e.1 rfl).elim
  · exact (e.1 v).elim
  · exact paired D p z l v t e
  exact paired D p z l.last v t.symm e

end Tack
