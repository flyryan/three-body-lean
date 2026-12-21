module

public import LineBridge.Frame

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet

lemma reading_small (g : Site U V) {b : ℕ} (h : b≤2) :
    column U V (B U V b) .third=0 := by
  rw [g.B_row]
  change measure (W U V) _ /depth U V=0
  rw [measure_scale,unmeasured g h,mul_zero,zero_div]

lemma reading_origin (g : Site U V) : column U V (B U V 0)=triple (-atPoint U V Pencil.l) 0 0 := by
  funext i
  cases i
  · have l:=g.scale_pos
    rw [g.B_row]
    simp only [column,triple]
    rw [shift_scale,factor,pow_zero,mul_one,div_mul_eq_mul_div,div_eq_iff l.ne']
    have d:=lambda (U:=U) (V:=V)
    unfold LineBridge.shift response scale
    linear_combination d
  · rw [g.B_row]
    change defect U _/tip U V=0
    rw [defect_scale,center_val,mul_zero,zero_div]
  · exact reading_small g (by decide)

lemma reading_one (g : Site U V) :
    column U V (B U V 1)=triple (atPoint U V Pencil.z) (-atPoint U V Pencil.n) 0 := by
  have p:=g.xp_ne
  have l:=g.scale_pos
  have t:=g.bump_pos
  have w:=size_pos g.left g.pos
  funext i
  cases i
  · rw [g.B_row]
    simp only [column,triple]
    rw [shift_scale,factor,pow_one,div_mul_eq_mul_div,div_eq_iff (mul_pos l t).ne',slope1]
    ring
  · rw [g.B_row]
    change defect U _/tip U V= -atPoint U V Pencil.n
    rw [defect_scale,tip,factor,pow_one]
    field_simp
    linear_combination numerator1 (V:=V) g.left
  · exact reading_small g (by decide)

lemma reading_two (g : Site U V) :
    column U V (B U V 2)=triple (-atPoint U V Pencil.nt) (-atPoint U V Pencil.h) 0 := by
  have p:=g.xp_ne
  have l:=g.scale_pos
  have t:=g.bump_pos
  have w:=size_pos g.left g.pos
  funext i
  cases i
  · rw [g.B_row]
    simp only [column,triple]
    rw [shift_scale,factor,div_mul_eq_mul_div,div_eq_iff (mul_pos l (sq_pos_of_pos t)).ne',neg_mul,slope2]
    ring
  · rw [g.B_row]
    change defect U _/tip U V= -atPoint U V Pencil.h
    rw [defect_scale,tip,factor]
    field_simp
    linear_combination numerator2 (V:=V) g.left
  · exact reading_small g (by decide)

lemma reading_high (g : Site U V) {b : ℕ} (k : 3≤b) :
    column U V (B U V b) .third= -ratio U V b := by
  have l:=g.scale_pos
  have t:=g.bump_pos
  have w:=size_pos g.left g.pos
  have m:=g.row3_ne
  rw [g.B_row]
  change measure (W U V) _ /depth U V=_
  rw [measure_scale,depth,factor,factor,ratio,
    show bump U V^b=bump U V^3*bump U V^(b-3) by rw [←pow_add,Nat.add_sub_of_le k]]
  change size U V/(scale U V*(bump U V^3*bump U V^(b-3)))*side U V b/
    (-(size U V/(scale U V*bump U V^3)*row3 U V))=_
  field_simp

lemma reading_three (g : Site U V) : column U V (B U V 3) .third= -1 := by
  rw [reading_high g le_rfl,ratio,Nat.sub_self,pow_zero,mul_one]
  exact congrArg Neg.neg (div_self g.row3_ne)

end LineBridge
