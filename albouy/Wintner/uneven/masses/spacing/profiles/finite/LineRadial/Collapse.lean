module

public import LineRadial.Truncate

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}

def radius {I : Type} (q : Flight I K) (w : K) := q.u.x^2+C w*q.z.x^2

omit [CharZero K] [Fintype I] in
lemma Start.radius (g : Start q 1) (w : K) : coeff 0 (radius q w)=1 := by
  have x:=g.ux.1
  have z:=g.zx.1
  rw [coeff_zero_eq_constantCoeff_apply] at x z
  rw [LineRadial.radius,coeff_zero_eq_constantCoeff_apply,map_add,map_pow,map_mul,map_pow,x,z]
  ring1

variable {n : ℕ}

omit [CharZero K] [Fintype I] in
lemma rad_eq (u : Flat n q.u) (z : Flat n q.z) (d : Table I K) (w : K) (i : I) :
    Agree n (rad d q 0 w i) (radius q w) := by
  rw [rad,radius,map_zero,zero_mul,add_zero]
  exact (u.along d i).quad.add ((Agree.same _).mul (z.along d i).quad)

lemma Base.common (g : Base d q 0 w) (u : Flat n q.u) (z : Flat n q.z) (i j : I) :
    Agree n (q.f i) (q.f j) := by
  have l:=rad_eq u z d w i
  have r:=rad_eq u z d w j
  have h : Agree n (rad d q 0 w i) (rad d q 0 w j):=
    fun t b => (l t b).trans (r t b).symm
  have h0:=g.toStart.radius w
  exact h.invert ((l 0 (by omega)).trans h0) ((r 0 (by omega)).trans h0)
    (g.f i) (g.f j) (g.rule i) (g.rule j)

lemma Base.next (g : Base d q 0 w) (m : Data p d) (u : Flat n q.u) (z : Flat n q.z)
    (j : I) (t : 0 < n) {v : Triple K⟦X⟧} (a : Drive d v (load d q v)) (o : Flat n v) :
    Flat (n+1) v := by
  have e (k : I → K) (k0 : takeWith k 1=0) :
      coeff n (scan k (load d q v))=0 := by
    have same (i : I) : coeff n (load d q v i)=coeff n (v.x*q.f j) :=
      ((o.along d i).mul (g.common u z i j)) n le_rfl
    rw [scanned]
    simp only [same,takeWith,←sum_mul]
    simp only [takeWith, Pi.one_apply,mul_one] at k0
    rw [k0,zero_mul]
  have e' : 2*(n:K)*(n+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr t.ne'))
      (by exact_mod_cast (show n+1≠0 by omega))
  constructor
  · intro i h
    rcases Nat.eq_or_lt_of_le h with r|r
    · rw [r];exact a.y.cleared t (o.y n le_rfl) (e _ m.y0) e'
    exact o.y i (by omega)
  · intro i h
    rcases Nat.eq_or_lt_of_le h with r|r
    · rw [r];exact a.z.cleared t (o.z n le_rfl) (e _ m.z0) e'
    exact o.z i (by omega)

structure Axis (q : Flight I K) (j : I) : Prop where
  uy : q.u.y=0
  uz : q.u.z=0
  zy : q.z.y=0
  zz : q.z.z=0
  f (i : I) : q.f i=q.f j

theorem Base.axis (g : Base d q 0 w) (m : Data p d) (j : I) : Axis q j := by
  have l (n : ℕ) : Flat (n+1) q.u ∧ Flat (n+1) q.z := by
    induction n with
    | zero =>
      have low (x : K⟦X⟧) (s : Seed x 0 0) (k : ℕ) (s' : k≤0+1) : coeff k x=0 := by
        rcases (show k=0 ∨ k=1 by omega) with r|r
        · exact r ▸ s.1
        · exact r ▸ s.2
      exact ⟨⟨low _ g.uy,low _ g.uz⟩,⟨low _ g.zy,low _ g.zz⟩⟩
    | succ n h => exact ⟨g.next m h.1 h.2 j (by omega) g.du h.1,
                         g.next m h.1 h.2 j (by omega) g.dz h.2⟩
  constructor
  · exact PowerSeries.ext fun n=> by rw [map_zero]; exact (l n).1.y n (by omega)
  · exact PowerSeries.ext fun n=> by rw [map_zero]; exact (l n).1.z n (by omega)
  · exact PowerSeries.ext fun n=> by rw [map_zero]; exact (l n).2.y n (by omega)
  · exact PowerSeries.ext fun n=> by rw [map_zero]; exact (l n).2.z n (by omega)
  · intro i
    exact PowerSeries.ext fun n=>g.common (l n).1 (l n).2 i j n (by omega)

omit [Fintype I] [CharZero K] in
lemma Axis.radial {j : I} (h : Axis q j) (d : Table I K) (w : K) (i : I) :
    rad d q 0 w i=radius q w := by
  simp only [rad,radius,lane,h.uy,h.uz,h.zy,h.zz,map_zero,mul_zero,zero_mul,add_zero]

end

end LineRadial
