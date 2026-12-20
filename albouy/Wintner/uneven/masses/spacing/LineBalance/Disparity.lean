module

public import LineBalance.Last

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

def innerFactor (a b : ℝ) := radial a+radial (a+b)-radial (a+b+a)
def outerFactor (a b : ℝ) := radial a-radial (a+b)+radial b

theorem coefficients (x : 0<a) (y : 0<b) :
    0 < innerFactor a b ∧ innerFactor a b<outerFactor a b := by
  have j:=add_pos x y
  have f:=add_pos j x
  unfold innerFactor outerFactor
  rw [radial_pos x,radial_pos j,radial_pos f,radial_pos y]
  have p:=one_div_lt_one_div_of_lt (sq_pos_of_pos j)
    (pow_lt_pow_left₀ (lt_add_of_pos_right (a+b) x) j.le (show 2≠0 by decide))
  refine ⟨by linarith [one_div_pos.mpr (sq_pos_of_pos x)],?_⟩
  have z : 1/b^2-2*(1/(a+b)^2)+1/(a+b+a)^2 =
      2*a^2*(2*a^2+6*a*b+3*b^2)/(b^2*(a+b)^2*(a+b+a)^2) := by
    field_simp
    ring
  have u:0<1/b^2-2*(1/(a+b)^2)+1/(a+b+a)^2:=by rw [z];positivity
  linarith

private lemma start (m : Label→ℝ) (a b κ : ℝ) :
    defect m (row a b a) κ 0=
      m 1*radial a+m 2*radial (a+b)+m 3*radial (a+b+a) ∧
    defect m (row a b a) κ 1=
      -m 0*radial a+m 2*radial b+m 3*radial (a+b)+κ*a := by
  have z:radial 0=0:=by simp [radial]
  have t : a+b+a-a=a+b:=by ring
  simp [defect,draw,Label,Fin.sum_univ_four,row,z,radial_neg,t,neg_mul]

/-- The opposite discrepancies of a symmetric diagram satisfy one
linear equation, including the purely reflected case. -/
theorem difference (p : ∀ i,0<m i) (g : OptionAt m a b a) :
    innerFactor a b*(m 0-m 3)=outerFactor a b*(m 2-m 1) := by
  rcases forced p g with u|⟨κ,h⟩
  · simp [u.1.1,u.1.2]
  have r:=h 0 1
  have s:=reflected h 0 1
  rw [(start _ _ _ _).1,(start _ _ _ _).2] at r s
  change m 2*radial a+m 1*radial (a+b)+m 0*radial (a+b+a)=
    -m 3*radial a+m 1*radial b+m 0*radial (a+b)+κ*a at s
  unfold innerFactor outerFactor
  linear_combination r-s

theorem wider (p : ∀ i,0<m i) (g : OptionAt m a b a) (k : m 1≠m 2) :
    |m 2-m 1| < |m 0-m 3| := by
  have d:=g.positive
  obtain ⟨r,s⟩:=coefficients d.1 d.2.1
  have e:=congrArg abs (difference p g)
  rw [abs_mul,abs_mul,abs_of_pos r,abs_of_pos (r.trans s)] at e
  rw [←mul_lt_mul_iff_right₀ r,e]
  exact mul_lt_mul_of_pos_right s (abs_pos.mpr (sub_ne_zero.mpr k.symm))

end LineBalance
