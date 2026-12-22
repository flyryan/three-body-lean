import LineBinaryRoots
import LineMomentFinal

/-! First-order regularity of every high branch and third-order regularity at resonance. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}


theorem high_regular (u : Data P H z) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L (2*d)) (e : op H C Q L=0) (n : d≠0)
    (a : op H C Q (P.i (2*d))/z ∈ P.S) :
    (L-P.i (2*d))/z ∈ P.S ∧ H L/z ∈ P.S := by
  have p := bound (m:=1) u c g b (P.const _) e (by rwa [pow_one]) (high n)
  rw [pow_one] at p
  refine ⟨p,?_⟩
  let Y := (L-P.i (2*d))/z
  have s : z*Y=L-P.i (2*d) := mul_div_cancel₀ _ u.nz
  have t := congrArg H s
  rw [prodD u.law,u.hz,u.law.sub,u.fixed,sub_zero,←mul_add] at t
  rw [←t,mul_div_cancel_left₀ _ u.nz]
  exact P.S.add_mem p (u.stable _ p)

theorem low_regular (u : Data P H z) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L (d/2)) (e : op H C Q L=0) (n : d≠0)
    (X Y v : K) (T : E)
    (p : T=P.i (d/2)+P.i X*z+P.i Y*z^2)
    (a : Value P (op H C Q T/z^3) v) :
    v=0 ∧ ∃ R ∈ P.S, L=T+z^3*R := by
  have t : Value P T (d/2) := by
    rw [p]
    simpa using ((P.const (d/2)).add ((P.const X).mul u.vanish)).add
      ((P.const Y).mul (u.vanish.pow 2))
  obtain ⟨w,j⟩ := resonance u c g b t e a n
  exact ⟨j,_,w,by rw [mul_div_cancel₀ _ (pow_ne_zero 3 u.nz),add_sub_cancel]⟩

end
end Three.LineBinary
