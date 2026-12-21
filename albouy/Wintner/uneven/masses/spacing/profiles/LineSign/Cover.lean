module

public import LineSign.Regions

@[expose] public section
namespace LineSign.Pencil.Gates

variable {U S : ℝ}

theorem positive {V : ℝ} (h : 0<U) (e : 0<V) : plain.Contains U V := by
  refine ⟨U,V,h,e,?_⟩
  simp [plain,Form.left_val,Form.right_val,Form.number_val]

theorem outer_covers (hu : 0<U) (hs : 0<S) (h0 : 13<9*U) :
    outer.Contains U (1+U*S) := by
  have k0 : 0<9*U-13:=by linarith
  have hx : 0<9*U-13:=by exact k0
  have hy : 0<U*S:=by positivity
  refine ⟨_,_,hx,hy,?_⟩
  simp only [outer,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  ring

theorem inner_covers (hu : 0<U) (_hs : 0<S) (h0 : 2*U<3) (h1 : 7<3*S) :
    inner.Contains U (1+U*S) := by
  have k0 : 0<3-2*U:=by linarith
  have hx : 0<(3-2*U)/U:=by positivity
  have hy : 0<S-7/3:=by linarith
  refine ⟨_,_,hx,hy,?_⟩
  simp only [inner,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  all_goals
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    ring

theorem slim_covers (hu : 0<U) (hs : 0<S) (h0 : 12*U<11) (h1 : 2*S<5) :
    slim.Contains U (1+U*S) := by
  have k0 : 0<11-12*U:=by linarith
  have k1 : 0<5-2*S:=by linarith
  have hx : 0<(11-12*U)/U:=by positivity
  have hy : 0<(5-2*S)/S:=by positivity
  refine ⟨_,_,hx,hy,?_⟩
  simp only [slim,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  all_goals
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    ring

theorem broad_covers (hu : 0<U) (hs : 0<S) (h0 : 2*U<3) (h1 : 3*S<5) :
    broad.Contains U (1+U*S) := by
  have k0 : 0<3-2*U:=by linarith
  have k1 : 0<5-3*S:=by linarith
  have hx : 0<(3-2*U)/U:=by positivity
  have hy : 0<(5-3*S)/S:=by positivity
  refine ⟨_,_,hx,hy,?_⟩
  simp only [broad,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  all_goals
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    ring

theorem corner_covers (_hu : 0<U) (_hs : 0<S) (h0 : 2*U<3) (h1 : 2*S<5) (h2 : 9<10*U) (h3 : 8<5*S) :
    corner.Contains U (1+U*S) := by
  have k0 : 0<3-2*U:=by linarith
  have k1 : 0<5-2*S:=by linarith
  have k2 : 0<10*U-9:=by linarith
  have k3 : 0<5*S-8:=by linarith
  have hx : 0<(10*U-9)/(3-2*U):=by positivity
  have hy : 0<(5*S-8)/(5-2*S):=by positivity
  let x:=(10*U-9)/(3-2*U)
  let y:=(5*S-8)/(5-2*S)
  have ex : x*(3-2*U)=10*U-9:=div_mul_cancel₀ _ k0.ne'
  have ey : y*(5-2*S)=5*S-8:=div_mul_cancel₀ _ k1.ne'
  refine ⟨x,y,hx,hy,?_⟩
  simp only [corner,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination -(5+2*y)*ex
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination -S*(5+2*y)*ex - (9+3*x)*ey

theorem trunk_covers (_hu : 0<U) (hs : 0<S) (h0 : 2*U<3) (h1 : 2*S<5) (h2 : 1<6*U) :
    trunk.Contains U (1+U*S) := by
  have k0 : 0<3-2*U:=by linarith
  have k1 : 0<5-2*S:=by linarith
  have k2 : 0<6*U-1:=by linarith
  have hx : 0<(6*U-1)/(3-2*U):=by positivity
  have hy : 0<(5-2*S)/S:=by positivity
  let x:=(6*U-1)/(3-2*U)
  let y:=(5-2*S)/S
  have ex : x*(3-2*U)=6*U-1:=div_mul_cancel₀ _ k0.ne'
  have ey : y*S=5-2*S:=div_mul_cancel₀ _ hs.ne'
  refine ⟨x,y,hx,hy,?_⟩
  simp only [trunk,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination -(2+y)*ex
  · apply (eq_div_iff (by positivity)).mpr
    linear_combination -S*(2+y)*ex + (1+3*x)*ey

theorem tip_covers (hu : 0<U) (hs : 0<S) (h0 : 5*U<1) (h1 : 2*S<5) :
    tip.Contains U (1+U*S) := by
  have k0 : 0<1-5*U:=by linarith
  have k1 : 0<5-2*S:=by linarith
  have hx : 0<(1-5*U)/U:=by positivity
  have hy : 0<(5-2*S)/S:=by positivity
  refine ⟨_,_,hx,hy,?_⟩
  simp only [tip,Form.left_val,Form.right_val,Form.number_val,Form.add_val,Form.mul_val]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  all_goals
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    ring

end LineSign.Pencil.Gates
