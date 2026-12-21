module

public import LineBox.Arithmetic

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {p q : Ball} {x y : ℝ}

lemma down_error (a b : ℤ) (h : b≠0) :
    |(a:ℝ)-(b:ℝ)*(↑(a/b):ℝ)|≤ |(b:ℝ)| := by
  have e : a-b*(a/b)=a%b:=by linarith [Int.emod_add_mul_ediv a b]
  have k : |a-b*(a/b)|≤ |b| := by
    rw [e,abs_of_nonneg (Int.emod_nonneg a h)]
    simpa using (Int.emod_lt a h).le
  exact_mod_cast k

lemma up_bound (a b : ℤ) (h : 0<b) :
    (a:ℝ) ≤ (↑(a/b+1):ℝ)*(b:ℝ) := by
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a h).le

lemma rectangle {A B c d r s : ℝ} (x : |A-c|≤r) (y : |B-d|≤s) :
    |A*B-c*d|≤ |c| * s+|d| * r+r*s := by
  rw [show A*B-c*d=c*(B-d)+d*(A-c)+(A-c)*(B-d) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left y (abs_nonneg _))
      (mul_le_mul_of_nonneg_left x (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul x y (abs_nonneg _) ((abs_nonneg _).trans x)

lemma Covers.raw (a : Covers p x) (b : Covers q y) : Covers (product p q) (x*y) := by
  intro v
  obtain ⟨u,w⟩:=Bool.and_eq_true_iff.mp (show (p.ok && q.ok)=true from v)
  let c:=p.c*q.c
  let s:=|p.c| * q.r+|q.c| * p.r+p.r*q.r
  change |K*(x*y)-(↑(c/unit):ℝ)| ≤ ↑(s/unit+2)
  have ht : |K*x*(K*y)-(c:ℝ)|≤(s:ℝ) := by
    simpa only [c,s,Int.cast_add,Int.cast_mul,Int.cast_abs] using rectangle (a u) (b w)
  have hz : |(c:ℝ)-K*↑(c/unit)|≤ |K| := down_error c unit positive_unit.ne'
  rw [abs_of_pos kpos] at hz
  have h := up_bound s unit positive_unit
  apply le_of_mul_le_mul_right _ kpos
  conv_lhs => arg 2; rw [←abs_of_pos kpos]
  rw [←abs_mul]
  rw [show (K*(x*y)-(↑(c/unit):ℝ))*K=
        K*x*(K*y)-(c:ℝ)+((c:ℝ)-K*↑(c/unit)) by ring]
  refine (abs_add_le ..).trans ((add_le_add ht hz).trans ?_)
  have d : (s:ℝ)≤(↑(s/unit+1):ℝ)*K := h
  conv_rhs => rw [show s/unit+2=s/unit+1+1 by ring,Int.cast_add,Int.cast_one,add_mul,one_mul]
  exact add_le_add d le_rfl

lemma Covers.mul (a : Covers p x) (b : Covers q y) : Covers (p*q) (x*y) := by
  change Covers (if empty p then _ else if empty q then _ else _) (x*y)
  split
  · rename_i e
    intro v
    rw [a.vanishes v e,zero_mul]
    change |K*0-↑(0:ℤ)|≤ ↑(0:ℤ)
    simp
  split
  · rename_i e
    intro v
    rw [b.vanishes v e,mul_zero]
    change |K*0-↑(0:ℤ)|≤ ↑(0:ℤ)
    simp
  exact a.raw b

end LineBox
