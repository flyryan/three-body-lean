module

public import LineBox.Round

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {p q : Ball} {x y : ℝ}

lemma denominator (b : Covers q y) (ok : q.ok=true) :
    ((|q.c|-q.r:ℤ):ℝ) ≤ |K*y| := by
  rw [Int.cast_sub,Int.cast_abs]
  have e:=abs_sub_abs_le_abs_sub (q.c:ℝ) (K*y)
  rw [abs_sub_comm] at e
  linarith [b ok]

lemma ratio_error {v C D x y r s : ℝ} (a : |K*x-C|≤r) (b : |K*y-D|≤s)
    (ne : K*y≠0) (g : |K*C-D*v| ≤ |D|) :
    |K*(x/y)-v| * |K*y| ≤ K*r+|v| * s+|D| := by
  have yn := right_ne_zero_of_mul ne
  rw [←abs_mul,show (K*(x/y)-v)*(K*y)=
    K*(K*x-C)+v*(D-K*y)+(K*C-D*v) by field_simp;ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) g)
  rw [abs_mul,abs_mul,abs_of_pos kpos,abs_sub_comm D]
  exact add_le_add (mul_le_mul_of_nonneg_left a kpos.le)
    (mul_le_mul_of_nonneg_left b (abs_nonneg _))

lemma Covers.div (a : Covers p x) (b : Covers q y) : Covers (p/q) (x/y) := by
  intro v
  let d:=|q.c|-q.r
  let c:=(unit*p.c)/q.c
  let t:=unit*p.r+|c| * q.r+|q.c|
  have ok : (p.ok && q.ok && decide (0<d))=true:=v
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨u,w⟩,e⟩:=ok
  have hr : 0≤q.r:=by exact_mod_cast (abs_nonneg _).trans (b w)
  have hn : q.c≠0:=by
    intro z
    rw [show d=|q.c|-q.r from rfl,z,abs_zero,zero_sub] at e
    exact (not_lt.mpr hr) (neg_pos.mp e)
  have r : |K*(p.c:ℝ)-(q.c:ℝ)*(c:ℝ)| ≤ |(q.c:ℝ)| := by
    have z:=down_error (unit*p.c) q.c hn
    rw [Int.cast_mul] at z
    exact z
  have ne := lt_of_lt_of_le (Int.cast_pos.mpr e : (0:ℝ)<d) (denominator b w)
  have le : |K*(x/y)-↑c| * |K*y| ≤ (t:ℝ) := by
    simpa only [t,Int.cast_add,Int.cast_mul,Int.cast_abs,K] using
      ratio_error (a u) (b w) (abs_pos.mp ne) r
  change |K*(x/y)-↑c| ≤ (↑(t/d+1):ℝ)
  exact le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left (denominator b w)
    (abs_nonneg _)).trans le).trans (up_bound t d e)) (Int.cast_pos.mpr e)

def relation : LineSeries.Link Ball ℝ :=
  ⟨Covers,Covers.zero,Covers.add,Covers.sub,Covers.mul⟩

end LineBox
