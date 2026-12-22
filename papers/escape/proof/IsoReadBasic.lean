import IsoTaylorFinal

/-! Extract one integer coefficient modulo logarithmic derivatives. -/
namespace Three.IsoRead
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall IsoIndicial IsoTaylor
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}
  {n i : ℕ} {c A B : K}


def Digit (P : LineValue.Point K E) (H : E → E) (z L : E) (n : ℕ) (X : K) : Prop :=
  LineWall.Silent P H (L/z^n-P.i X)

theorem scale (u : Data P H z) (c : K) (h : LineWall.Silent P H L) :
    LineWall.Silent P H (P.i c*L) := by
  obtain ⟨T,j⟩ := h
  refine ⟨P.i c*T,?_⟩
  rw [prodD u.law,u.fixed,zero_mul,zero_add,←mul_sub]
  simpa only [mul_zero] using (P.const c).mul j

theorem divide (u : Data P H z) (k : c≠0)
    (h : LineWall.Silent P H (P.i c*L/z^n-P.i X)) (e : c*Y=X) : Digit P H z L n Y := by
  have v := scale u c⁻¹ h
  rw [←e,map_mul,map_inv₀,mul_div_assoc,←mul_sub,inv_mul_cancel_left₀
    ((map_ne_zero P.i).mpr k)] at v
  exact v

variable [CharZero K] [CharZero E]

theorem obstruction (u : Data P H z) (k : c=0)
    (h : LineWall.Silent P H (P.i c*L/z^n-P.i X)) : X=0 := by
  rw [k,map_zero,zero_mul,zero_div,zero_sub] at h
  exact neg_eq_zero.mp (h.read u.site (P.const X).neg)

lemma derivative (u : Data P H z) (q : Row K) (l : K) (W : E) (n : ℕ) :
    LineWall.Silent P H ((lin P q l H W - P.i (q.indicial l n)*W)/z^n) := by
  let a := q.a*l
  let b := q.b*l+q.d+n*a
  refine ⟨(P.i a*H W+P.i b*W)/z^n,?_⟩
  rw [u.site.fraction,u.law.add,prodD u.law,u.fixed,prodD u.law,u.fixed]
  convert P.zero using 1
  simp only [a,b,lin,Row.indicial,map_mul,map_add,map_ofNat,map_natCast,map_pow]
  ring

end
end Three.IsoRead
