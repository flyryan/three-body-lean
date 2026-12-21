module

public import LineSign.Reserve

@[expose] public section
namespace LineSign

namespace Form

def raise (z a : ℤ) (n : ℕ) : ℤ := if n=0 then a else a*z^n

/-- Evaluate the total-degree homogenization, without constructing its expansion. -/
def get (x y z : ℤ) : Form → ℤ
  | .left => x
  | .right => y
  | .atom n => n
  | .neg f => -get x y z f
  | .add f g =>
    raise z (get x y z f) (g.deg - f.deg) + raise z (get x y z g) (f.deg - g.deg)
  | .mul f g => get x y z f * get x y z g
  | .pow f k => get x y z f ^ k

theorem cast_raise (z a : ℤ) (n : ℕ) : (raise z a n:ℝ)=(a:ℝ)*(z:ℝ)^n := by
  by_cases h : n=0 <;> simp [raise,h]

theorem value_get (x y z : ℤ) (f : Form) (e : z≠0) :
    (get x y z f:ℝ)=val ((x:ℝ)/z) ((y:ℝ)/z) f * (z:ℝ)^f.deg := by
  have ez : (z:ℝ)≠0:=by exact_mod_cast e
  induction f with
  | left | right => simp [get,val,deg,div_mul_cancel₀ _ ez]
  | atom n => simp [get,val,deg]
  | neg f ih => simp only [get,val,deg,Int.cast_neg,ih,neg_mul]
  | mul f g hi hj =>
    rw [get,val,deg,Int.cast_mul,hi,hj,pow_add,mul_mul_mul_comm]
  | pow f n hi =>
    rw [get,val,deg,Int.cast_pow,hi,mul_pow,pow_mul]
  | add f g hi hj =>
    have eq (a b : ℕ) : a+(b-a)=max a b := by omega
    rw [get,val,deg,Int.cast_add,cast_raise,cast_raise,hi,hj]
    rw [mul_assoc _ ((z:ℝ)^_),mul_assoc _ ((z:ℝ)^_),←pow_add,←pow_add,eq,eq,
      max_comm g.deg,add_mul]

def integer (x y : ℤ) (p : Form) := get x y 1 p

lemma integer_cast (x y : ℤ) (f : Form) : (integer x y f:ℝ)=val x y f := by
  simpa [integer] using value_get x y 1 f one_ne_zero

end Form

end LineSign
