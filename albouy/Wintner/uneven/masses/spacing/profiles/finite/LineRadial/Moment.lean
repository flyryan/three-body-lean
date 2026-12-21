module

public import LineRadial.Loads

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

def first (q b : Flight I K) (w : K) := q.u.x*b.u.y+C w*(q.z.x*b.z.y)
def second (q b : Flight I K) (w : K) := q.u.x*b.u.z+C w*(q.z.x*b.z.z)

def twiceR (q b : Flight I K) (p : Params K) :=
  2*(q.m.x*(C (-p.n)*q.m.z)) + C p.a*(q.m.y*q.m.y) +
  2*(C p.p*(q.m.y*q.m.z)) + C p.l*(q.m.z*q.m.z) -
  2*(C p.n*second q b p.w)

def twiceS (q b : Flight I K) (p : Params K) :=
  2*(q.m.x*(q.m.y-C p.k*q.m.z)) +
  2*(C p.d*(q.m.y*q.m.z)) + C p.e*(q.m.z*q.m.z) +
  2*first q b p.w - 2*(C p.k*second q b p.w)

omit [CharZero K] in
lemma Axis.form (h : Axis q j) (a : I→K) (d : Table I K) (b : Flight I K) (w : K) :
    scan a (delta d q b w)=
      2*q.u.x*scan a (lane d b.u)+scan a (fun i=>lane d q.m i^2)+
      2*C w*q.z.x*scan a (lane d b.z) := by
  have e : delta d q b w = (fun i=>2*q.u.x*lane d b.u i + lane d q.m i ^ 2 +
      2*C w*q.z.x*lane d b.z i) := by
    funext i
    simp only [delta,lane,h.uy,h.uz,h.zy,h.zz,mul_zero,add_zero]
  rw [e,scan_add,scan_add,scan_left,scan_left a (2*C w*q.z.x)]

omit [CharZero K] in
lemma Axis.projR (h : Axis q j) (a : Data p d) (b : Flight I K) :
    scan d.ay (delta d q b p.w)=twiceR q b p := by
  rw [h.form,scan_lane,scan_lane,scan_square,
    a.y0,a.yt,a.ys,a.ytt,a.yts,a.yss,map_zero,twiceR,map_neg,second]
  ring1

omit [CharZero K] in
lemma Axis.projS (h : Axis q j) (a : Data p d) (b : Flight I K) :
    scan d.az (delta d q b p.w)=twiceS q b p := by
  rw [h.form,scan_lane,scan_lane,scan_square,
    a.z0,a.zt,a.zs,a.ztt,a.zts,a.zss,map_zero,map_one,map_neg,twiceS,first,second]
  ring1

omit [Fintype I] [CharZero K] in
lemma proj_one (q b : Flight I K) (p : Params K) (j : I) (n : ℕ) :
    coeff n (first q b p.w)=(output q b p.w j).first p n := by
  rw [first,map_add,coeff_C_mul,times,times]
  rfl

omit [Fintype I] [CharZero K] in
lemma proj_two (q b : Flight I K) (p : Params K) (j : I) (n : ℕ) :
    coeff n (second q b p.w)=(output q b p.w j).second p n := by
  rw [second,map_add,coeff_C_mul,times,times]
  rfl

omit [Fintype I] in
lemma proj_r (q b : Flight I K) (p : Params K) (j : I) (n : ℕ) :
    coeff n (twiceR q b p)=2*(output q b p.w j).r p n := by
  rw [twiceR,State.r,my]
  simp only [map_add,map_sub,coeff_ofNat_mul,coeff_C_mul,proj_two q b p j]
  rw [times,times,times,times]
  simp only [output]
  ring1

omit [Fintype I] in
lemma proj_s (q b : Flight I K) (p : Params K) (j : I) (n : ℕ) :
    coeff n (twiceS q b p)=2*(output q b p.w j).s p n := by
  rw [twiceS,State.s,mh]
  simp only [map_add,map_sub,coeff_ofNat_mul,coeff_C_mul,proj_one q b p j,proj_two q b p j]
  rw [times,times,times]
  simp only [output]
  ring1

end

end LineRadial
