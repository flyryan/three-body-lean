module

public import LineGrain.Saving

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

def leading (y : Flight I (Biv K)) : PS K := X*y.z.z - X^2*y.u.z

omit [Fintype I] [CharZero K] in
lemma Free.lead (e : Free y) : Budget 3 (leading y) :=
  (Budget.clock.mul e.zz).sub (Budget.clock.sq.mul e.uz)

omit [Fintype I] [CharZero K] in
theorem Free.error (e : Free y) : Budget 4 (vol y-leading y) := by
  have a : vol y-leading y =
      ((y.u.x-1)*y.m.y+(y.m.y-X))*y.z.z-y.u.x*y.m.z*y.z.y+
      y.u.y*(y.m.z*y.z.x-y.m.x*y.z.z)+y.u.z*y.m.x*y.z.y-
      y.u.z*((y.m.y-X)*y.z.x+X*(y.z.x-X)) := by
    rw [vol,volume,leading]
    ring1
  rw [a]
  have p : Budget 4 (((y.u.x-1)*y.m.y+(y.m.y-X))*y.z.z) :=
    ((e.ux.mul e.m.y).add e.my).mul e.zz
  have q : Budget 4 (y.u.x*y.m.z*y.z.y) := (e.u.x.mul e.mz).mul e.zy
  have r : Budget 4 (y.u.y*(y.m.z*y.z.x-y.m.x*y.z.z)) :=
    e.uy.mul ((e.mz.mul e.z.x).sub ((e.mx.mul e.zz).drop (by decide)))
  have t : Budget 4 (y.u.z*y.m.x*y.z.y) :=
    ((e.uz.mul e.mx).mul e.zy).drop (by decide)
  have u : Budget 4 (y.u.z*((y.m.y-X)*y.z.x+X*(y.z.x-X))) :=
    e.uz.mul ((e.my.mul e.z.x).add (Budget.clock.mul e.zx))
  exact (((p.sub q).add r).add t).sub u

omit [Fintype I] [CharZero K] in
lemma Free.total (e : Free y) : Budget 3 (vol y) := by
  have g:=(e.error.drop (show (3:ℤ)≤4 by decide)).add e.lead
  rwa [sub_add_cancel] at g

theorem degrees (d : Table I K) (n : ℕ) : Cap ((n:ℤ)-5) (screen d n) := by
  intro i j t
  rw [screen,test,Polynomial.coeff_divX]
  exact (free d).total n (i+1) j (by omega)

theorem highest (d : Table I K) (n i j : ℕ) (p : n=5+2*(i+j)) :
    ((screen d n).coeff i).coeff j =
    ((coeff n (leading (universal d))).coeff (i+1)).coeff j := by
  have t:=(free d).error n (i+1) j (by omega)
  rw [map_sub,Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero] at t
  rw [screen,test,Polynomial.coeff_divX]
  exact t

#print axioms degrees
#print axioms highest

end

end LineGrain
