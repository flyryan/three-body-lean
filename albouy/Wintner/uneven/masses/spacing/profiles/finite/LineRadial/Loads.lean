module

public import LineRadial.Output

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

omit [CharZero K] in
lemma Axis.load (h : Axis q j) (d : Table I K) (u : Triple K⟦X⟧) (a : I → K) :
    scan a (LineRadial.load d q u) =
      (C (takeWith a 1)*u.x+C (takeWith a d.t)*u.y+C (takeWith a d.s)*u.z)*q.f j := by
  have l : LineRadial.load d q u=(fun i=>lane d u i*q.f j) := by
    funext i
    rw [LineRadial.load, h.f i]
  rw [l,scanning,scan_lane]

omit [CharZero K] in
lemma Axis.loadx (h : Axis q j) (a : Data p d) (b : Flight I K) (n : ℕ) :
    coeff n (scan d.ax (LineRadial.load d q q.u))=(output q b p.w j).loadx n := by
  rw [h.load,a.x0,a.xt,a.xs,h.uy,h.uz,map_zero,map_neg,map_one,mul_zero,mul_zero,
      add_zero,add_zero,neg_one_mul,neg_mul,map_neg,times]
  rfl

omit [CharZero K] in
lemma Axis.loadz (h : Axis q j) (a : Data p d) (b : Flight I K) (n : ℕ) :
    coeff n (scan d.ax (LineRadial.load d q q.z))=(output q b p.w j).loadz n := by
  rw [h.load,a.x0,a.xt,a.xs,h.zy,h.zz,map_zero,map_neg,map_one,mul_zero,mul_zero,
      add_zero,add_zero,neg_one_mul,neg_mul,map_neg,times]
  rfl

omit [CharZero K] in
lemma Axis.loadc (h : Axis q j) (a : Data p d) (b : Flight I K) (n : ℕ) :
    coeff n (scan d.ax (LineRadial.load d q q.m))=(output q b p.w j).loadc p n := by
  rw [h.load,a.x0,a.xt,a.xs,map_zero,map_neg,map_one,zero_mul,add_zero,neg_one_mul,
    add_mul,neg_mul,mul_assoc,map_add,map_neg,coeff_C_mul,times,times]
  rfl

omit [CharZero K] [Fintype I] in
lemma my (p : Params K) (q b : Flight I K) (j : I) :
    (output q b p.w j).my p=row (C (-p.n)*q.m.z) := by
  funext n
  simp only [State.my,output,row,coeff_C_mul]

omit [CharZero K] [Fintype I] in
lemma mh (p : Params K) (q b : Flight I K) (j : I) :
    (output q b p.w j).mh p=row (q.m.y-C p.k*q.m.z) := by
  funext n
  simp only [State.mh,output,row,map_sub,coeff_C_mul]

omit [CharZero K] in
lemma Axis.loady (h : Axis q j) (a : Data p d) (b : Flight I K) (n : ℕ) :
    coeff n (scan d.ay (LineRadial.load d q q.m))=(output q b p.w j).loady p n := by
  rw [h.load,a.y0,a.yt,a.ys,map_zero,zero_mul,zero_mul,add_zero,zero_add,
    State.loady,my,times]
  rfl

omit [CharZero K] in
lemma Axis.loadh (h : Axis q j) (a : Data p d) (b : Flight I K) (n : ℕ) :
    coeff n (scan d.az (LineRadial.load d q q.m))=(output q b p.w j).loadh p n := by
  rw [h.load,a.z0,a.zt,a.zs,map_zero,map_one,map_neg,zero_mul,one_mul,zero_add,
    neg_mul,←sub_eq_add_neg,State.loadh,mh,times]
  rfl

end

end LineRadial
