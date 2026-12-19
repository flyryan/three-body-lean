module

public import Beam.Answer

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

/-- Three distinct real projective roots of a quadratic force it to vanish. -/
lemma three_roots {a b c x y u v r s : ℝ}
    (q : a*x^2+b*x*y+c*y^2=0) (p : a*u^2+b*u*v+c*v^2=0)
    (h : a*r^2+b*r*s+c*s^2=0) (g : x*v-y*u≠0) (d : x*s-y*r≠0) (l : u*s-v*r≠0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have e := mul_ne_zero (mul_ne_zero g d) l
  refine ⟨mul_left_cancel₀ e ?_,mul_left_cancel₀ e ?_,mul_left_cancel₀ e ?_⟩
  · linear_combination v*s*(u*s-v*r)*q-y*s*(x*s-y*r)*p+y*v*(x*v-y*u)*h
  · linear_combination -(u*s+v*r)*(u*s-v*r)*q+(x*s+y*r)*(x*s-y*r)*p-(x*v+y*u)*(x*v-y*u)*h
  · linear_combination u*r*(u*s-v*r)*q-x*r*(x*s-y*r)*p+x*u*(x*v-y*u)*h

lemma scalar {x y u v : ℝ} (e : x≠0 ∨ y≠0) (t : x*v-y*u=0) :
    ∃ s : ℝ,u=s*x ∧ v=s*y := by
  rcases e with h|h
  · exact ⟨u/x,by field_simp,by field_simp;linear_combination t⟩
  exact ⟨v/y,by field_simp;linear_combination -t,by field_simp⟩

lemma span_two {x y h x' y' h' : ℝ} (d : x*y'-y*x'≠0) :
    ∃ a b : ℝ,h=a*x+b*y ∧ h'=a*x'+b*y' := by
  refine ⟨(h*y'-y*h')/(x*y'-y*x'),(x*h'-h*x')/(x*y'-y*x'),?_,?_⟩ <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff d] <;> ring

end Sail
