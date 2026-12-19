module

public import Tack.Fence

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

namespace Fence
variable (H : Fence m X Y g)
include H

lemma forced (l : All a b c d) (e : ¬Edge X Y g a b) (f : ¬Edge X Y g a c) :
    Edge X Y g a d ∧ 0<Y a*(Y a-Y d) := by
  obtain ⟨i,u,v⟩ := H.neighbor a
  rcases l.cases i with h|h|h|h <;> subst i
  · exact (u.1 rfl).elim
  · exact (e u).elim
  · exact (f u).elim
  exact ⟨u,v⟩

lemma opposite (l : All a b c d) (e : ¬Edge X Y g a c)
    (f : ¬Edge X Y g a d) (h : ¬Edge X Y g b d) : ¬Edge X Y g b c := by
  obtain ⟨A,p⟩ := H.pair _ H.acts H.positive
  have s (i j : Label) (t : i≠j) (u : ¬Edge X Y g i j) : A i/Y i+A j/Y j=0 := by
    have r := p i j t
    rw [mark,ite_eq_right u] at r
    field_simp [H.nz]
    linear_combination r
  have k := s _ _ l.ik e
  have m := s _ _ l.il f
  have n := s _ _ l.jl h
  have v : A b/Y b+A c/Y c=0 := by linarith
  field_simp [H.nz] at v
  intro t
  apply t.mark_ne H.positive
  rw [←p _ _ l.jk]
  linear_combination v

lemma chain (l : All a b c d) (u : Y a<Y b) (v : Y b<Y c) (w : Y c<Y d) :
    False := by
  have p := H.skip u v
  have q := H.skip u (v.trans w)
  have r := H.skip v w
  have s := H.opposite l p q r
  have k := (H.forced l.first.mid.last s r).2
  have e := (H.forced l.mid.first (fun t=>p t.rev) (fun t=>s t.rev)).2
  have n : 0<Y b := pos_of_mul_pos_left k (sub_pos.mpr u).le
  exact e.not_ge (mul_nonpos_of_nonneg_of_nonpos (n.trans v).le (sub_nonpos.mpr w.le))

end Fence

end Tack
