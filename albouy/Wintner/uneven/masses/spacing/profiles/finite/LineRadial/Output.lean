module

public import LineRadial.Collapse

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

def output (q b : Flight I K) (w : K) (j : I) : State K where
  x := row q.u.x
  z := row q.z.x
  c := row q.m.x
  y := row q.m.y
  h := row q.m.z
  u := row b.u.y
  v := row b.u.z
  f := row b.z.y
  j := row b.z.z
  rad3 := row (q.f j)
  rad5 := row (fifth (radius q w) (q.f j))

omit [Fintype I] [CharZero K] in
theorem start (v : Start q 1) (u : Start b 0) (w : K) (j : I) :
    Origin (output q b w j) := by
  exact ⟨v.ux,v.zx,v.mx,v.my,v.mz,u.uy,u.uz,u.zy,u.zz,v.f j,
    fifth_start (v.radius w) (v.f j)⟩

omit [CharZero K] in
lemma Base.pure (g : Base d q 0 w) (h : Axis q j) :
    radius q w ^ 3 * q.f j ^ 2 = 1 := by
  simpa only [h.radial] using g.rule j

omit [Fintype I] [CharZero K] in
lemma observed (p : Params K) (q b : Flight I K) (j : I) :
    (output q b p.w j).rad p=row (radius q p.w) := by
  funext n
  simp only [output,State.rad,radius,pow_two,row,map_add,coeff_C_mul]
  rw [times,times]

theorem Base.inv3 (g : Base d q 0 p.w) (h : Axis q j) (b : Flight I K) :
    ∀ i, 0 < i → (output q b p.w j).rad3 i=
      invStep 3 ((output q b p.w j).rad p) (output q b p.w j).rad3 i := by
  rw [observed]
  have a:=g.toStart.radius p.w
  exact (radial 3 a).mp ((cubic a (g.f j)).mp (g.pure h))

theorem Base.inv5 (g : Base d q 0 p.w) (h : Axis q j) (b : Flight I K) :
    ∀ i, 0 < i → (output q b p.w j).rad5 i=
      invStep 5 ((output q b p.w j).rad p) (output q b p.w j).rad5 i := by
  rw [observed]
  have a:=g.toStart.radius p.w
  exact (radial 5 a).mp (eq_five a (g.f j) (g.pure h))

theorem Advance.convert {v a : K⟦X⟧} {l : Series K} (e : Advance v a)
    (j : ∀ n, coeff n a=l n) :
    ∀ n, 0 < n → row v (n+1)=kick (row v) l n := by
  have m : row a=l := funext j
  intro n l'
  rw [←m]
  exact e.step l'

end

end LineRadial
