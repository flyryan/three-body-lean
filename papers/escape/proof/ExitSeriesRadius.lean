import ExitSeriesBasic

/-! At infinity a reciprocal radius starts with its chosen sign. -/
namespace Three.ExitSeries
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


lemma inverse (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a) (d : a^2=1) :
    Term P s r⁻¹ 0 a := by
  have w : a≠0 := by intro e;rw [e,sq,zero_mul] at d;exact zero_ne_one d
  have g:=l.inv w
  rw [inv_div,inv_eq_of_mul_eq_one_right (show a*a=1 from (sq a).symm.trans d)] at g
  refine ⟨?_,by rwa [map_zero,sub_zero,←div_eq_mul_inv]⟩
  have y:=q.mul g
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ n,zero_mul] at y
  exact y

lemma shiftValue (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) (b : K) : Value P ((s+P.i b)/r) a := by
  have u:=inverse n q l d
  have v:=u.next
  rw [map_zero,sub_zero] at v
  rw [div_eq_mul_inv,add_mul]
  simpa only [mul_zero,add_zero] using v.add ((P.const b).mul u.value)

lemma reduce (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) (t : K) : Value P (s*(P.i t/r^2)) 0 := by
  have u:=inverse n q l d
  have v:=u.next
  rw [map_zero,sub_zero] at v
  rw [div_eq_mul_inv,←inv_pow,sq,show s*(P.i t*(r⁻¹*r⁻¹))=P.i t*(s*r⁻¹)*r⁻¹ by ring]
  simpa only [mul_zero] using ((P.const t).mul v).mul u.value

end
end Three.ExitSeries
