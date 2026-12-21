module

public import LineRadial.Variation

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

variable {A : Type} [CommRing A]

def volume (u m z : Triple A) : A :=
  u.x*(m.y*z.z-m.z*z.y)+u.y*(m.z*z.x-m.x*z.z)+u.z*(m.x*z.y-m.y*z.x)

def responseVol (q b : Flight I A) := volume b.u q.m q.z + volume q.u b.m q.z +
  volume q.u q.m b.z

omit [CharZero K] [Fintype I] in
lemma Axis.vol (h : Axis q j) (b : Flight I K) (w : K) (i : ℕ) :
    coeff i (responseVol q b) = (output q b w j).vol i := by
  have a : (output q b w j).hi=row (q.u.x*b.z.z-q.z.x*b.u.z) := by
    funext k
    rw [State.hi,row,map_sub,times,times]
    rfl
  have c : (output q b w j).lo=row (q.u.x*b.z.y-q.z.x*b.u.y) := by
    funext k
    rw [State.lo,row,map_sub,times,times]
    rfl
  rw [State.vol,a,c]
  have t : responseVol q b = q.m.y*(q.u.x*b.z.z-q.z.x*b.u.z) -
      q.m.z*(q.u.x*b.z.y-q.z.x*b.u.y) := by
    simp only [responseVol,volume,h.uy,h.uz,h.zy,h.zz]
    ring1
  rw [t,map_sub,times,times]
  rfl

omit [CharZero K] [Fintype I] in
theorem Axis.planar (h : Axis q j) : volume q.u q.m q.z = 0 := by
  simp only [volume,h.uy,h.uz,h.zy,h.zz]
  ring1

/-- The common plane identities cannot persist even to first order
in the transverse weight, at any value of the other weight. -/
theorem first_variation (j : I) (l : Data p d) (a : Base d q 0 p.w)
    (o : Tangent d q b p.w) (n : p.n ≠ 0)
    (g : ¬(p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0)) :
    ∃ i, 6 ≤ i ∧ i≤23 ∧ coeff i (responseVol q b)≠0 := by
  obtain ⟨i,h,r,y⟩:=LineScale.witness (law l a o j) n g
  exact ⟨i,h,r,by rw [(a.axis l j).vol b p.w]; exact y⟩

#print axioms first_variation

end

end LineRadial
