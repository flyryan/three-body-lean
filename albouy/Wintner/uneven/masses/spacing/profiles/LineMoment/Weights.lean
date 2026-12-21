module

public import LineMoment.Sweep
public import Four.Labels

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}

/-! Coordinates 0,1,1+u,1+u+v with the first two heights set to zero.
No triple of the four points is required to be noncollinear. -/

def weights (u v p q : ℝ) : Label → ℝ :=
  ![(u+v)*p-u*q,(1+u)*q-(1+u+v)*p,-q,p]

structure Shape (u v p q : ℝ) : Prop where
  hu : 0<u
  hv : 0<v
  nonline : p≠0 ∨ q≠0

variable {w : Label → ℝ}

/-- Multiplying instead of dividing handles a vanishing cofactor. -/
def lift (m w : Label → ℝ) : Label → ℝ :=
  ![m 0*w 1*w 2*w 3,m 1*w 0*w 2*w 3,m 2*w 0*w 1*w 3,m 3*w 0*w 1*w 2]

def minor (m w : Label → ℝ) (i j : Label) : ℝ := w i*m j-w j*m i

lemma weighted_sum (m w : Label→ℝ) :
    w 0*lift m w 0 + w 1*lift m w 1 + w 2*lift m w 2 + w 3*lift m w 3 =
      (m 0+m 1+m 2+m 3)*w 0*w 1*w 2*w 3 := by
  simp only [lift, Matrix.cons_val]
  ring

lemma Shape.one_minor (h : Shape u v p q) :
    let w := weights u v p q
    w 0*w 1*w 2≠0 ∨ w 0*w 1*w 3≠0 ∨ w 0*w 2*w 3≠0 ∨ w 1*w 2*w 3≠0 := by
  simp only [weights,Matrix.cons_val]
  have a:=h.hu
  have b:=h.hv
  by_cases i : p=0
  · subst p
    have j:=h.nonline.resolve_left (by simp)
    simp only [mul_zero,sub_zero,zero_sub]
    left
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero a.ne' j))
      (mul_ne_zero (by positivity) j)) (neg_ne_zero.mpr j)
  by_cases j : q=0
  · subst q
    simp only [mul_zero,sub_zero,zero_sub]
    right;left
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) i)
      (neg_ne_zero.mpr (mul_ne_zero (by positivity) i))) i
  right;right
  by_cases r : (u+v)*p-u*q=0
  · right
    refine mul_ne_zero (mul_ne_zero ?_ (neg_ne_zero.mpr j)) i
    intro s
    apply mul_ne_zero b.ne' i
    linear_combination (1+u)*r + u*s
  exact Or.inl (mul_ne_zero (mul_ne_zero r (neg_ne_zero.mpr j)) i)

lemma Shape.rigid (h : Shape u v p q) (hm : ∀ i,0<m i)
    (hw : w=weights u v p q) :
    ¬ (lift m w 1=lift m w 0 ∧ lift m w 2=lift m w 1 ∧ lift m w 3=lift m w 2) := by
  rintro ⟨e,f,g⟩
  have a : w 0+w 1+w 2+w 3=0 := by
    simp only [hw,weights,Matrix.cons_val]
    ring
  have b:=weighted_sum m w
  rw [g,f,e,←add_mul,←add_mul,←add_mul,a,zero_mul] at b
  have k : w 0*w 1*w 2*w 3=0 := by
    apply mul_left_cancel₀ (show m 0+m 1+m 2+m 3≠0 from
      (add_pos (add_pos (add_pos (hm 0) (hm 1)) (hm 2)) (hm 3)).ne')
    rw [←mul_assoc,←mul_assoc,←mul_assoc,←b,mul_zero]
  have d : w 0*w 1*w 2≠0 ∨ w 0*w 1*w 3≠0 ∨ w 0*w 2*w 3≠0 ∨ w 1*w 2*w 3≠0 := hw.symm ▸ h.one_minor
  have ab : lift m w 0=0 := by
    have t : w 2≠0 ∨ w 3≠0 := by
      simp only [hw,weights,Matrix.cons_val,neg_ne_zero]
      exact h.nonline.symm
    rcases t with t|t
    · apply (mul_eq_zero.mp ?_).resolve_left t
      rw [←e,←f]
      simp only [lift,Matrix.cons_val]
      linear_combination m 2*k
    · apply (mul_eq_zero.mp ?_).resolve_left t
      rw [←e,←f,←g]
      simp only [lift,Matrix.cons_val]
      linear_combination m 3*k
  rw [ab] at e
  rw [e] at f
  rw [f] at g
  simp only [lift,Matrix.cons_val,mul_assoc] at ab e f g d
  rcases d with r|r|r|r
  · exact mul_ne_zero (hm 3).ne' r g
  · exact mul_ne_zero (hm 2).ne' r f
  · exact mul_ne_zero (hm 1).ne' r e
  · exact mul_ne_zero (hm 0).ne' r ab

end LineMoment
