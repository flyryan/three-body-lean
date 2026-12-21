module

public import LineVary.Flow

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]
variable {I : Type} [Fintype I] {d : Table I A} {y : Flight I A}
  {r w : A} {q : Pair A K}

def vol (y : Flight I A) := volume y.u y.m y.z

omit [Fintype I] in
lemma up_volume (q : Pair A K) (y : Flight I A) :
    q.up (vol y) = vol (move q.up y) := by
  simp only [vol,volume,map_add,map_sub,map_mul,move,Triple.apply]

omit [Fintype I] in
lemma diff_volume (q : Pair A K) (y : Flight I A) :
    q.diff (vol y)=responseVol (move q.up y) (move q.diff y) := by
  simp only [vol,volume,responseVol,map_add,map_sub,Pair.diff_mul,map_mul,move,Triple.apply]
  ring1

variable {E : Type} [Field E] [CharZero E] {j : Pair A E} {p : LineScale.Params E}

/-- For every specialization at r=0 the constant term disappears. -/
lemma flat (i : I) (a : Base d y r w) (m : Data p (push j.atV d))
    (u : j.atV r=0) (h : j.atV w=p.w) (n : ℕ) : j.atV (coeff n (vol y))=0 := by
  have v:=value j a
  rw [u,h] at v
  rw [←Pair.up_coeff,up_volume,vol,(v.axis m i).planar,map_zero]

/-- At every characteristic-zero value of the normal weight, at least one
linear coefficient in the transverse weight survives. Only the first
eighteen rows, starting at order six, are tested. -/
theorem surviving (i : I) (a : Base d y r w) (s : Fixed j d)
    (u : j.atV r=0) (v : j.slope r=1) (z : j.slope w=0) (h : j.atV w=p.w)
    (m : Data p (push j.atV d)) (n : p.n ≠ 0)
    (g : ¬(p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0)) :
    ∃ k,6 ≤ k ∧ k ≤ 23 ∧ j.slope (coeff k (vol y))≠0 := by
  have c:=value j a
  have l:=linear s u v z a
  rw [u,h] at c
  rw [h] at l
  obtain ⟨k,b,f,x⟩:=first_variation i m c l n g
  exact ⟨k,b,f,by rw [←Pair.diff_coeff,diff_volume]; exact x⟩

end

end LineVary
