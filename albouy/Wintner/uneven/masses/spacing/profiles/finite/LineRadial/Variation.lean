module

public import LineRadial.Adjust

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

omit [CharZero K] in
lemma Axis.scan_change (h : Axis q j) (k : I → K) (b : Flight I K) (d : Table I K)
    (u v : Triple K⟦X⟧) (y : u.y=0) (z : u.z=0) :
    scan k (change d q b u v) =
    (C (takeWith k 1)*v.x+C (takeWith k d.t)*v.y+C (takeWith k d.s)*v.z)*q.f j+
      u.x * scan k b.f := by
  have e : change d q b u v=(fun i=>lane d v i*q.f j+u.x*b.f i) := by
    funext i
    rw [change,h.f i]
    simp only [lane,y,z]
    ring1
  rw [e,scan_add,scanning,scan_lane,scan_left]

lemma Axis.loaduy (h : Axis q j) (l : Data p d) (a : Base d q 0 p.w)
    (o : Tangent d q b p.w) (u v : Triple K⟦X⟧) (y : u.y=0) (z : u.z=0) (n : ℕ) :
    coeff n (scan d.ay (change d q b u v)) =
      -p.n * cv (row v.z) (row (q.f j)) n -
      3*cv (row u.x) ((output q b p.w j).qr p) n := by
  rw [h.scan_change _ _ _ _ _ y z,l.y0,l.yt,l.ys,map_zero,zero_mul,zero_mul,
    add_zero,zero_add,map_add,mul_assoc,coeff_C_mul,cv_right (h.qr l a o),times]
  ring1

lemma Axis.loaduz (h : Axis q j) (l : Data p d) (a : Base d q 0 p.w)
    (o : Tangent d q b p.w) (u v : Triple K⟦X⟧) (y : u.y=0) (z : u.z=0) (n : ℕ) :
    coeff n (scan d.az (change d q b u v)) =
      cv (row v.y) (row (q.f j)) n-p.k*cv (row v.z) (row (q.f j)) n -
      3*cv (row u.x) ((output q b p.w j).qs p) n := by
  rw [h.scan_change _ _ _ _ _ y z,l.z0,l.zt,l.zs,map_zero,map_one,zero_mul,one_mul,
    zero_add,add_mul,map_add,map_add,mul_assoc,coeff_C_mul,cv_right (h.qs l a o),times,times]
  ring1

/-- Recover the full scalar recurrence, with the force normalization fixed.
The equations are required as series, with no truncation premise. -/
theorem law (l : Data p d) (a : Base d q 0 p.w) (o : Tangent d q b p.w) (j : I) :
    Law p (output q b p.w j) := by
  have h:=a.axis l j
  exact ⟨start a.toStart o.toStart _ _, a.inv3 h b, a.inv5 h b,
    a.du.x.convert (h.loadx l b),a.dz.x.convert (h.loadz l b),
    a.dm.x.convert (h.loadc l b),a.dm.y.convert (h.loady l b),a.dm.z.convert (h.loadh l b),
    o.du.y.convert (h.loaduy l a o _ _ h.uy h.uz),
    o.du.z.convert (h.loaduz l a o _ _ h.uy h.uz),
    o.dz.y.convert (h.loaduy l a o _ _ h.zy h.zz),
    o.dz.z.convert (h.loaduz l a o _ _ h.zy h.zz)⟩

end

end LineRadial
