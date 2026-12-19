module

public import Tack.Chain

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

lemma ends (l : All a b c d) (v : Y a=Y b) (p : ¬Edge X Y g a d) (q : ¬Edge X Y g b d) :
    False := by
  have e := H.forced l.last (fun t=>t.1 v) p
  have h := H.forced l.last.first (fun t=>t.1 v.symm) q
  have f := H.forced l.roll.roll.roll (fun t=>p t.rev) (fun t=>q t.rev)
  exact (H.limit l.mid.first e.1.rev h.1.rev).2 f.1.rev

lemma side (l : All a b c d) (v : Y b=Y c) (p : Edge X Y g a b) :
    0<Y b*(Y b-Y a) := by
  have f : ¬Edge X Y g b d := fun q=>(H.limit l.first.last p.rev q).1 v
  exact (H.forced l.first.mid.last (fun t=>t.1 v) f).2

lemma toward (l : All a b c d) (v : Y b=Y c) (p : ¬Edge X Y g a d) :
    0<Y b*(Y b-Y a) := by
  by_cases f : Edge X Y g a b
  · exact H.side l v f
  rw [v]
  exact H.side l.mid v.symm (H.forced l.last f p).1

lemma middle (l : All a b c d) (e : Y a<Y b) (f : Y b=Y c) (h : Y c<Y d) :
    False := by
  rw [←f] at h
  have p := H.skip e h
  have w := H.toward l f p
  have t := H.toward l.roll.roll.roll.mid.last f (fun u=>p u.rev)
  have s := pos_of_mul_pos_left w (sub_pos.mpr e).le
  exact t.not_ge (mul_nonpos_of_nonneg_of_nonpos s.le (sub_nonpos.mpr h.le))
end Fence

end Tack
