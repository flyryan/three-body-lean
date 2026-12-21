module

public import LinePath.Reciprocal

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

/-- Powers of the reciprocal path drop after canceling the three transverse
and one (or two) gravitational factors. The squared speed has weight two. -/
lemma lift_rate (h : 4+k≤n) {a u z s : ℝ} {Q : ℝ[X]} (hs : s≠0)
    (F : Rate d n k (s*a) s (s*u) (s^2*z)=s^3*Q.eval s) :
    Rate d n k a 1 u z=(s⁻¹)^(n-4-k)*Q.eval s := by
  have r := homogeneous hs (d.change a 1 u z) n
  rw [change_scale,mul_one] at r
  have g : s^n=s^(n-4-k)*s^4*s^k := by
    rw [←pow_add,←pow_add]
    congr 1;omega
  rw [Rate,mul_pow,div_mul_eq_div_div] at F
  rw [Rate]
  rw [g] at r
  have y : s^(n-4-k)*s^4*s^k * (output (d.change a 1 u z) n/a^k)=
      s*(s^k*(s^3*Q.eval s)) := by
    rw [←mul_div_assoc,←r,mul_div_assoc,←F]
    congr 1
    field_simp
  apply mul_left_cancel₀ (show s^(n-4-k)*s^4*s^k≠0 by positivity)
  rw [y,inv_pow]
  field_simp

theorem degree (f : Frame d flat) (h : 4+k≤n) (i : Index flat n k)
    (a b u v z x y : ℝ) (ne : a≠0 ∨ b≠0) (hf : flat → u=0 ∧ v=0) :
    ∃ P : ℝ[X], P.natDegree≤n-4-k ∧ ∀ t:ℝ, a+t*b≠0 →
    Rate d n k (a+t*b) 1 (u+t*v) (z+t*x+t^2*y) = P.eval t := by
  let A : ℝ[X]:=C a+X*C b
  have hA : A≠0 := by
    intro e
    have r:=congrArg (eval (0:ℝ)) e
    simp [A] at r
    have s:=congrArg (eval (1:ℝ)) e
    simp [A,r] at s
    exact ne.elim (· r) (· s)
  obtain ⟨P,p⟩:=form (A:=A) (E:=1) (U:=C u+X*C v) (Z:=C z+X*C x+X^2*C y)
    f (fun g=>by simp [(hf g).1,(hf g).2]) (n:=n) (by omega) i
  have t (r : ℝ) (e : a+r*b≠0) :
      Rate d n k (a+r*b) 1 (u+r*v) (z+r*x+r^2*y)=P.eval r:=by
    simpa only [A,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_one,one_pow,one_mul] using
      p r (by simpa only [A,eval_add,eval_mul,eval_C,eval_X] using e)
  refine ⟨P,?_,t⟩
  obtain ⟨Q,q⟩:=form (A:=X*C a+C b) (E:=X) (U:=X*C u+C v) (Z:=X^2*C z+X*C x+C y)
    f (fun g=>by simp [(hf g).1,(hf g).2]) (n:=n) (by omega) i
  apply reciprocal (Q:=Q)
  filter_upwards [eventually_atTop_not_isRoot hA,eventually_gt_atTop (0:ℝ)] with r er hr
  have b₀ : a+r*b≠0:=by simpa only [IsRoot,A,eval_add,eval_mul,eval_C,eval_X] using er
  rw [←t _ b₀]
  have e := lift_rate (d:=d) (a:=a+r*b) (u:=u+r*v) (z:=z+r*x+r^2*y)
    (Q:=Q) h (inv_ne_zero hr.ne')
  rw [inv_inv] at e
  apply e
  have g (x y : ℝ) : r⁻¹*(x+r*y)=r⁻¹*x+y:=by field_simp
  rw [g,g,show r⁻¹^2*(z+r*x+r^2*y)=r⁻¹^2*z+r⁻¹*x+y by field_simp]
  simpa only [eval_add,eval_mul,eval_C,eval_X,eval_pow] using
    q r⁻¹ (by simpa only [eval_add,eval_mul,eval_C,eval_X,←g] using mul_ne_zero (inv_ne_zero hr.ne') b₀)

end LinePath
