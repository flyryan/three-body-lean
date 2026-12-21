module

public import LineBalance.TwoValues

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical

/-- Reparametrize the power series. The third coordinate is stored without
the transverse speed factor, so it carries one power less. -/
def weight (t : ℝ) : Col → ℝ
  | .top => t⁻¹
  | _ => 1

def dilate (d : Seed ℝ) (t : ℝ) :=
  {d with U:=t • d.U, V:=t • d.V, a:=t*d.a, w:=t^2*d.w}

structure Through (t : ℝ) (q r : Tape ℝ) (n : ℕ) : Prop where
  col : ∀ c k, k≤n+1 → ∀ i, r.body c k i=t^k*weight t c*q.body c k i
  edge : ∀ k, k≤n → ∀ i j, r.edge k i j=t^k*q.edge k i j

variable {t : ℝ} {q r : Tape ℝ} {n m k : ℕ}

lemma first (t0 : t≠0) (d : Seed ℝ) :
    Through t (start d) (start (dilate d t)) 0 := by
  constructor
  · intro c k g i
    interval_cases k <;> cases c <;>
      simp [start,grow,initial,speed,dilate,weight,t0]
  · intro k g i j
    obtain rfl : k=0:=by omega
    simp [start,dilate]

lemma Through.diff (h : Through t q r n) (c : Col) (g : k≤n+1) (i j : Label) :
    LineSeries.diff (r.body c k) i j=t^k*weight t c*LineSeries.diff (q.body c k) i j := by
  rw [LineSeries.diff,LineSeries.diff,h.col c k g,h.col c k g,mul_sub]

lemma Through.sq (h : Through t q r n) (c : Col) (g : k≤n+1) (i j : Label) :
    sqRow (r.body c) i j k=t^k*weight t c^2*sqRow (q.body c) i j k := by
  rw [sqRow,sqRow,sum_range,sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have b: l≤k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [h.diff c (b.trans g),h.diff c (Nat.sub_le .. |>.trans g)]
  conv_rhs => rw [show t^k = t^l*t^(k-l) by rw [←pow_add,Nat.add_sub_of_le b]]
  ring

lemma Through.quad (h : Through t q r n) (t0 : t≠0)
    (d : Seed ℝ) (g : k≤n+1) (i j : Label) :
    metric (dilate d t) r.body i j k=t^k*metric d q.body i j k := by
  simp only [metric,h.sq _ g,weight,dilate]
  field_simp

lemma Through.edge_step (h : Through t q r n) (t0 : t≠0) (d : Seed ℝ) (i j : Label) :
    updateEdge (dilate d t) r n i j=t^(n+1)*updateEdge d q n i j := by
  rw [updateEdge,updateEdge]
  split
  · rw [mul_zero]
  change d.sq i j*_ = t^(n+1)*(d.sq i j*_)
  rw [mul_left_comm (t^(n+1))]
  congr 1
  rw [sum_range,sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have b: l≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [h.quad t0 d (show l+1≤n+1 by omega),h.edge _ (Nat.sub_le ..)]
  change d.slope n l *_=_
  conv_rhs => rw [show t^(n+1)=t^(l+1)*t^(n-l) by rw [←pow_add];congr 1;omega]
  ring

end LinePath
