import StraightRowsSpin

/-! Finitely many candidate slopes and a nonzero longitudinal residue. -/
namespace Three.StraightRows
noncomputable section
open Polynomial
variable {A B x y p q a b c : ℝ}


def slopes (a b c : ℝ) : ℝ[X] :=
  let U := C c*(C a*(X+1)+C b)
  let V := C a*(C c*(X+1)+C b*X)
  3*U*V*(X+1)-(U+V)*(U+V*X)

theorem scaled (a b c x y : ℝ) (hy : y≠0) :
    (slopes a b c).eval (x/y) * y^3 =
      form (left a b c x y) (right a b c x y) x y := by
  simp only [slopes,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  unfold form left right
  field_simp

theorem regular (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : slopes a b c ≠ 0 := by
  have k := scaled a b c c a ha.ne'
  have e : right a b c c a=left a b c c a := by unfold right left; ring
  rw [e] at k
  have j : form (left a b c c a) (left a b c c a) c a = (left a b c c a)^2*(c+a) := by
    unfold form
    ring
  intro m
  rw [m,eval_zero,zero_mul,j] at k
  exact (show 0<(left a b c c a)^2*(c+a) by unfold left; positivity).ne k

theorem finite (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ S : Finset ℝ, ∀ x y p q : ℝ, 0<x → 0<y → p≠0 ∨ q≠0 →
      Rows (left a b c x y) (right a b c x y) x y p q → x/y ∈ S := by
  classical
  refine ⟨(slopes a b c).roots.toFinset, ?_⟩
  intro x y p q hx hy nz j
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (regular ha hb hc)).mpr
  have k := (scaled a b c x y hy.ne').trans (singular hx hy j nz)
  exact (mul_eq_zero.mp k).resolve_right (pow_ne_zero 3 hy.ne')

theorem longitudinal (ha : 0<A) (hb : 0<B) (hx : 0<x) (hy : 0<y) :
    let u := A*y+B*x
    let v := B*(x+y)+(A-B)*y
    let w := A*(x+y)-(A-B)*x
    u-w*y/(x+y)=x*u/(x+y) ∧ 0<u-w*y/(x+y) ∧
    u-v*x/(x+y)=y*u/(x+y) ∧ 0<u-v*x/(x+y) := by
  have h : 0 < x+y := by positivity
  have k : A*y+B*x - (A*(x+y)-(A-B)*x)*y/(x+y) = x*(A*y+B*x)/(x+y) := by
    field_simp
    ring
  have l : A*y+B*x - (B*(x+y)+(A-B)*y)*x/(x+y) = y*(A*y+B*x)/(x+y) := by
    field_simp
    ring
  exact ⟨k,k.symm ▸ (by positivity),l,l.symm ▸ (by positivity)⟩

end
end Three.StraightRows
