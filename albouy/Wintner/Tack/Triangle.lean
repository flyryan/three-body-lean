module

public import Tack.Max

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma Edge.squared (e : Edge X Y g i j) : (X i-X j)^2=g^2*(Y i-Y j)^2 := by
  have s := congrArg (fun x:ℝ=>x^2) e.scale
  simp only [mul_pow,sq_abs] at s
  exact s

lemma same_ratio {w : ℝ}
    (p : X a-X b=w*(Y a-Y b)) (e : Edge X Y g a b)
    (f : Edge X Y g a c) (h : Edge X Y g b c) : X a-X c=w*(Y a-Y c) := by
  have u := sub_ne_zero.mpr e.1
  have s := e.squared
  rw [p,mul_pow] at s
  have t := mul_right_cancel₀ (pow_ne_zero 2 u) s
  have k := f.squared
  have n := h.squared
  rw [←t] at k n
  by_cases o : w=0
  · rw [o,zero_pow (by decide : 2≠0),zero_mul,sq_eq_zero_iff] at k
    rw [k,o,zero_mul]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show w*(Y a-Y b)*(X a-X c-w*(Y a-Y c))=0 by
    linear_combination k/2-n/2-(X a+X b-2*X c-w*(Y a-Y b))*p/2
    )).resolve_left
  exact mul_ne_zero o u

lemma different (D : Diagram m X Y) (u : Y a≠Y b) (v : Y a≠Y c)
    (w : Y b≠Y c) (h : ∀ i j,Y i≠Y j → Edge X Y g i j) : False := by
  let t := (X a-X b)/(Y a-Y b)
  have p : X a-X b=t*(Y a-Y b) := by unfold t;field_simp [sub_ne_zero.mpr u]
  have r := same_ratio p (h a b u) (h a c v) (h b c w)
  have z : X b-X c=t*(Y b-Y c) := by linear_combination r-p
  have g (i : Label) : X a-X i=t*(Y a-Y i) := by
    by_cases l : Y a=Y i
    · have q := same_ratio z (h _ _ w) (h b i (by rw [←l];exact u.symm)) (h c i (by rw [←l];exact v.symm))
      linear_combination p+q
    by_cases q : Y b=Y i
    · exact same_ratio r (h _ _ v) (h _ _ l) (h _ _ (by rw [←q];exact w.symm))
    exact same_ratio p (h _ _ u) (h _ _ l) (h _ _ q)
  exact D.wide t (fun i j=>by linear_combination g j-g i)

end Tack
