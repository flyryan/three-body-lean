import IsoTurnFrame

/-! The unforced base has constant spin. A radial base cannot sustain a nonzero mixed acceleration. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


def spinSq (B U : V E) := (B ×₃ U) ⋆₃ (B ×₃ U)

variable (a : Frame F B H U W s q t x)
include a

lemma Frame.transverse (h : t≠0) (k : q-s≠0) : B ×₃ U≠0 := by
  intro i
  have g:=congrArg (fun u:V E=>u ⋆₃ H) (double_cross B B U)
  rw [i,cross_zero,zero_dot,sub_dot,mul_dot,mul_dot,a.right,mul_zero,zero_sub,
    a.size] at g
  have b : U ⋆₃ H=0:=by
    apply (mul_eq_zero.mp (neg_eq_zero.mp g.symm)).resolve_left (pow_ne_zero 2 a.nx)
  have y:=a.first_rate
  rw [b,a.law.zero] at y
  have z:=a.second
  rw [←y,mul_zero] at z
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h) k) (pow_ne_zero 2 a.nx)) z.symm

lemma Frame.spin [CharZero E] (h : j^2=spinSq B U) (n : j≠0) : F j=0 := by
  have v:=congrArg F h
  rw [spinSq,dif_dot a.law,a.normal,zero_dot,dot_zero,add_zero,sq,prodD a.law] at v
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero n)
  linear_combination v

lemma Frame.volume :
    ((B ×₃ U) ⋆₃ H)^2=spinSq B U*(H ⋆₃ H)-x^2*(U ⋆₃ H)^2 := by
  have g:=cross_sq (B ×₃ U) H
  rw [cross_double,dot_comm H B,dot_comm H U,a.right,zero_smul,zero_sub] at g
  have i : (-(U ⋆₃ H) • B) ⋆₃ (-(U ⋆₃ H) • B)=x^2*(U ⋆₃ H)^2:=by
    rw [mul_dot,dot_mul,a.size]
    ring
  rw [←neg_smul,i] at g
  unfold spinSq
  linear_combination g

end
end Three.IsoTurn
