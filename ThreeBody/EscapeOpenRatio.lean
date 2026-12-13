module

public import ThreeBody.EscapeOpen

/-! # A shape chart that is independent of translation, orientation of the frame and scale -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace ShapePatch
variable {P : Start} {x u y v c : ℂ} {s : Space3}

/-- y/x in the physical Jacobi frame, defined on the whole sphere apart
from the binary point where x is zero. -/
def ratio (s : Space3) : ℂ :=
  ⟨√3*s 1/(2*(1+s 0)),√3*s 2/(2*(1+s 0))⟩

lemma denominator (y : ℂ) : 1 + (shape 1 y) 0 = 6 / sizeSq 1 y := by
  have hd : 0 < sizeSq 1 y := size_pos (.inl one_ne_zero)
  change 1 + (3*‖(1:ℂ)‖^2-4*‖y‖^2)/sizeSq 1 y = _
  rw [norm_one]
  field_simp
  unfold sizeSq
  rw [norm_one]
  ring

lemma unit_ratio (y : ℂ) : ratio (shape 1 y) = y := by
  have hd : 0 < sizeSq 1 y := size_pos (.inl one_ne_zero)
  have h (d : ℝ) : √3*(4*√3*d/sizeSq 1 y)/(2*(6/sizeSq 1 y)) = d := by
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [ratio,denominator]
  change (⟨√3*(4*√3*⟪(1:ℂ),y⟫/sizeSq 1 y)/(2*(6/sizeSq 1 y)),
     √3*(4*√3*cross 1 y/sizeSq 1 y)/(2*(6/sizeSq 1 y))⟩:ℂ) = y
  rw [h,h]
  simp [cross]

lemma of_jacobi (hx : x ≠ 0) (y : ℂ) : ratio (shape x y) = y/x := by
  rw [normalize_shape hx,unit_ratio]

lemma inverse (hp : ‖s‖ = 1) (hd : 1+s 0 ≠ 0) : shape 1 (ratio s) = s := by
  obtain ⟨x,y,hh,rfl⟩ := sphere_lift hp
  have h : x ≠ 0 := by
    intro he
    rw [(binary_iff hh).mpr he] at hd
    exact hd (show (1:ℝ) + -1 = 0 by norm_num)
  rw [of_jacobi h,← normalize_shape h]

lemma ordinary_denominator {Q : Bodies ℂ} (ho : Sundman.ordinary Q) :
    1 + bodyShape Q 0 ≠ 0 := by
  have hx := norm_pos_iff.mp ho.1
  have hd : 0 < sizeSq 1 (outerGap Q / leftGap Q) := size_pos (.inl one_ne_zero)
  rw [bodyShape,normalize_shape hx,denominator]
  positivity

lemma ratio_cont (hd : 1+s 0 ≠ 0) : ContinuousAt ratio s := by
  have h (i : Fin 3) : Continuous (fun p : Space3 => p i) := PiLp.continuous_apply _ _ _
  have hg : ratio = fun p : Space3 => ((√3*p 1/(2*(1+p 0)) : ℝ) : ℂ) +
      ((√3*p 2/(2*(1+p 0)) : ℝ) : ℂ)*Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I _ _
  rw [hg]
  have hu := h 0
  have hv := h 1
  have hw := h 2
  fun_prop (disch := exact mul_ne_zero (by norm_num) hd)

end ShapePatch

end ThreeBody.Release.Escape
