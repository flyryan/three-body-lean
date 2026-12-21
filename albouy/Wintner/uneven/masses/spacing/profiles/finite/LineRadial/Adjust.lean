module

public import LineRadial.Moment

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {q b : Flight I K} {w : K} {p : Params K}
variable {j : I}

omit [CharZero K] in
lemma Axis.tilt (h : Axis q j) (a : Base d q 0 w) (o : Tangent d q b w) (k : I → K) :
    2*scan k b.f = -3*(scan k (delta d q b w)*fifth (radius q w) (q.f j)) := by
  have e (i : I) : 2*b.f i = -3*(delta d q b w i*fifth (radius q w) (q.f j)) := by
    have t:=o.rule i
    rw [h.radial,h.f i] at t
    rw [tangent (a.pure h) t]
    ring1
  rw [←scan_left,←scanning,←scan_left]
  exact congrArg (scan k) (funext e)

omit [CharZero K] in
lemma twice_cv {v z : K⟦X⟧} {r : Series K} (h : ∀ t,coeff t v=2*r t) (n : ℕ) :
    coeff n (v*z)=2*cv r (row z) n := by
  rw [times,cv,cv,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [row,h,mul_assoc]

lemma Axis.qr (h : Axis q j) (l : Data p d) (a : Base d q 0 p.w)
    (o : Tangent d q b p.w) (n : ℕ) :
    coeff n (scan d.ay b.f)= -3*(output q b p.w j).qr p n := by
  have t:=congrArg (coeff n) (h.tilt a o d.ay)
  rw [h.projR l,neg_mul,map_neg,coeff_ofNat_mul,coeff_ofNat_mul,twice_cv (proj_r q b p j)] at t
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  rw [t,State.qr]
  simp only [output]
  ring1

lemma Axis.qs (h : Axis q j) (l : Data p d) (a : Base d q 0 p.w)
    (o : Tangent d q b p.w) (n : ℕ) :
    coeff n (scan d.az b.f)= -3*(output q b p.w j).qs p n := by
  have t:=congrArg (coeff n) (h.tilt a o d.az)
  rw [h.projS l,neg_mul,map_neg,coeff_ofNat_mul,coeff_ofNat_mul,twice_cv (proj_s q b p j)] at t
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  rw [t,State.qs]
  simp only [output]
  ring1

omit [CharZero K] in
lemma cv_right {v z : K⟦X⟧} {r : Series K} (h : ∀ t,coeff t z= -3*r t) (n : ℕ) :
    coeff n (v*z)= -3*cv (row v) r n := by
  rw [times,cv,cv,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [row,h]
  ring1

end

end LineRadial
