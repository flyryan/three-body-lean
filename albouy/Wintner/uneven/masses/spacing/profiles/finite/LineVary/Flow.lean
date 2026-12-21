module

public import LineVary.Initial

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]
variable {I : Type} [Fintype I] {d : Table I A} {y : Flight I A}
  {r w : A} {q : Pair A K}

omit [Fintype I] in
lemma up_rad (q : Pair A K) (d : Table I A) (y : Flight I A) (r w : A) (i : I) :
    q.up (rad d y r w i) = rad (push q.atV d) (move q.up y) (q.atV r) (q.atV w) i := by
  simp only [rad,map_add,map_mul,map_pow,Pair.up_C,up_lane,move]

omit [Fintype I] in
lemma diff_rad (s : Fixed q d) (u : q.atV r=0) (v : q.slope r=1) (z : q.slope w=0)
    (y : Flight I A) (i : I) :
    q.diff (rad d y r w i) =
    delta (push q.atV d) (move q.up y) (move q.diff y) (q.atV w) i := by
  simp only [rad,map_add,Pair.diff_mul,Pair.diff_C,Pair.diff_square,
    map_pow,Pair.up_C,up_lane,diff_lane s,move,delta,u,v,z,
    map_zero,map_one,one_mul,zero_mul,add_zero,zero_add]
  ring1

lemma up_force (q : Pair A K) {u : Triple A⟦X⟧} (h : Drive d u (load d y u)) :
    Drive (push q.atV d) (u.apply q.up)
      (load (push q.atV d) (move q.up y) (u.apply q.up)) := by
  have p:=up_drive q h
  simp only [load,map_mul,up_lane] at p
  exact p

lemma diff_force (s : Fixed q d) {u : Triple A⟦X⟧} (h : Drive d u (load d y u)) :
    Drive (push q.atV d) (u.apply q.diff)
      (change (push q.atV d) (move q.up y) (move q.diff y) (u.apply q.up) (u.apply q.diff)) := by
  have p:=diff_drive s h
  simp only [load,Pair.diff_mul,up_lane,diff_lane s] at p
  exact p

theorem value (q : Pair A K) (a : Base d y r w) :
    Base (push q.atV d) (move q.up y) (q.atV r) (q.atV w) := by
  refine ⟨up_start q a.toStart,?_,up_force q a.du,up_force q a.dm,up_force q a.dz⟩
  intro i
  have h:=congrArg q.up (a.rule i)
  rw [map_mul,map_pow,map_pow,map_one,up_rad] at h
  exact h

theorem linear (s : Fixed q d) (u : q.atV r=0) (v : q.slope r=1) (z : q.slope w=0)
    (a : Base d y r w) :
    Tangent (push q.atV d) (move q.up y) (move q.diff y) (q.atV w) := by
  refine ⟨diff_start q a.toStart,?_,diff_force s a.du,diff_force s a.dz⟩
  intro i
  have h:=congrArg q.diff (a.rule i)
  rw [Pair.diff_mul,Pair.diff_cube,Pair.diff_square,map_pow,map_pow,up_rad,
    diff_rad s u v z,u,Pair.diff_one] at h
  exact h

end

end LineVary
