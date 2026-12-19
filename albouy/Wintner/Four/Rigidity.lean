module

public import Four.Rates

/-! If a homographic plane tilts, the scale and the angular speed
inside the plane must both be stationary. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] {D : Derivation ℤ F F} {e f n : V F}
    {r a b c : F}

theorem Rates.coefficients (s : Rates D e f n a b c) (hr : r ≠ 0)
    (p : Panel D e f (two D r e)) (q : Panel D e f (two D r f)) :
    lift D r a b c = 0 ∧ lift D r (-a) c b = 0 ∧
    D (r^3*(b^2-c^2)) = 0 ∧ D (-(r^3*b*c+r^3*b*c)) = 0 := by
  have t := s.frame
  have h := p.projections t
  have g := q.projections t
  rw [s.left] at h
  rw [s.right] at g
  simp only [add_dotProduct,smul_dotProduct,t.en,t.fn,t.nn,t.ef,t.fe,t.ne,t.nf,t.ez,t.fz,
    smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at h g
  refine ⟨(mul_eq_zero.mp h.2.2).resolve_left (pow_ne_zero _ hr),
    (mul_eq_zero.mp g.2.2).resolve_left (pow_ne_zero _ hr),?_,?_⟩
  · have eq : r^3*(b^2-c^2) = diag D r (-a) c - diag D r a b := by unfold diag;ring
    rw [eq,map_sub,g.2.1,h.1,sub_zero]
  have eq : -(r^3*b*c+r^3*b*c) = side D r (-a) c b + side D r a b c := by
    unfold side;rw [map_neg];ring
  rw [eq,map_add,g.1,h.2.1,add_zero]

theorem algebra [CharZero F] (hr : r ≠ 0) (h : b^2+c^2 ≠ 0)
    (p : lift D r a b c = 0) (q : lift D r (-a) c b = 0)
    (x : D (r^3*(b^2-c^2)) = 0) (y : D (-(r^3*b*c+r^3*b*c)) = 0) :
    D r = 0 ∧ a = 0 := by
  simp only [lift] at p q
  simp only [map_neg,map_add,map_sub,D.leibniz,D.leibniz_pow,smul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat] at x y
  have clear : ∀ x : F, r^2*x=0 → x=0 := fun _ e =>
    (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hr)
  have u : D r*(b^2-c^2) + 4*r*a*b*c = 0 := by
    apply clear
    linear_combination 2*b*r^2*p - 2*c*r^2*q - x
  have v : 2*D r*b*c - 2*r*a*(b^2-c^2) = 0 := by
    apply clear
    linear_combination 2*c*r^2*p + 2*b*r^2*q + y
  have m : (b^2+c^2)^2 * D r = 0 := by
    linear_combination (b^2-c^2)*u + 2*b*c*v
  have k : (2*r*(b^2+c^2)^2)*a = 0 := by
    linear_combination 2*b*c*u - (b^2-c^2)*v
  exact ⟨(mul_eq_zero.mp m).resolve_left (pow_ne_zero _ h),
    (mul_eq_zero.mp k).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hr)
      (pow_ne_zero _ h))⟩

end Four
