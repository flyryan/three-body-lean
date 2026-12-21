module

public import LineBasis.Uniqueness

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}


local notation "F" => (gravity m X)
local notation "H" => (pair m X)

lemma trace_identity (p : X 0=0) (q : Y 0=0) (r : Z 0=0) (d : bracket X Y Z≠0)
    {i j : ℝ} (g : F X=(-l) • X) (h : F Y=i • X + (-n) • Y)
    (u : F Z=j • X + (-k) • Z) : tr F= -l-n-k := by
  have w:=derived F (fun _=>act_fix ..) p q r
  rw [g,h,u,bracket_scale₁,bracket_add₂,bracket_scale₂,bracket_same,mul_zero,zero_add,
    bracket_scale₂,bracket_add₃,bracket_scale₃,swapped,mul_zero,zero_add,bracket_scale₃] at w
  apply mul_right_cancel₀ d
  linear_combination -w

/-- At an eigenline the cubic obstruction is the second moment times
an explicit resonance factor. -/
lemma evaluate (p : X 0=0) (q : Y 0=0) {i : ℝ}
    (g : F X=(-l) • X) (h : F Y=i • X + (-n) • Y)
    (w : tr F= -l-n-k) :
    480*obstruction X Y F H l=(12*(l+k)-47*n)*bracket X Y (H Y Y) := by
  have z : H Y Y 0=0:=act_fix ..
  have o:=derived F (fun _=>act_fix ..) p q z
  rw [g,h,w,bracket_scale₁,bracket_add₂,bracket_scale₂,bracket_same,mul_zero,zero_add,
    bracket_scale₂] at o
  have b : bracket X Y (H Y X)=0:=by
    rw [tilt_x,h,bracket_add₃,bracket_scale₃,swapped,bracket_scale₃,swapped',
      mul_zero,mul_zero,add_zero]
  unfold LineGuard.obstruction LineGuard.wave LineGuard.tangent LineGuard.ratio LineGuard.knot
  rw [h,w,bracket_add₃,bracket_scale₃,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [bracket_add₂,bracket_add₃,bracket_scale₂,bracket_scale₃,b,bracket_same]
  linear_combination -5*o

lemma either_zero (p : X 0=0) (q : Y 0=0) (r : Z 0=0) (d : bracket X Y Z≠0)
    {i j : ℝ} (g : F X=(-l) • X) (h : F Y=i • X + (-n) • Y)
    (u : F Z=j • X + (-k) • Z)
    (e : obstruction X Y F H l=0) :
    12*(l+k)=47*n ∨ bracket X Y (H Y Y)=0 := by
  have t:=evaluate p q g h (trace_identity p q r d g h u)
  rw [e,mul_zero,eq_comm,mul_eq_zero,sub_eq_zero] at t
  exact t

end LineZero
