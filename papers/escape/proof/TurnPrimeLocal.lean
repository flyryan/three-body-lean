import TurnFieldFinal

/-! An exact primitive forces a transverse zero to stay on its divisor. -/
namespace Three.TurnPrime
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero E] {ψ : K[X] →+* E}
  {D Z Y : E → E} {d : K → K} {S : Subring E} {p w : K[X]}
  {u x y H A L : E}


lemma preserve (a : Local S u) (d : Law D) (e : Law Y)
    (k : Stable S D) (j : Stable S Y) (s : H∈S) (t : H⁻¹∈S) (h : H≠0)
    (i : D u≠0) (b : (D u)⁻¹∈S)
    (v : D L=H*ratio Y x) (g : Multiple S u x) (n : x≠0) : Multiple S u (Y u) := by
  have e₁ : H*ratio Y x∈S := by
    apply Locus.residue d k a.reg a.ints i b (a.clear L) S.zero_mem
    · rw [mul_left_comm]
      exact S.mul_mem s (a.log e j _)
    rw [v,zero_mul,add_zero]
  have r := S.mul_mem t e₁
  rw [inv_mul_cancel_left₀ h] at r
  have m : x∈S:=by
    obtain ⟨q,w,l⟩:=g
    rw [l];exact S.mul_mem a.reg w
  obtain ⟨l,y,o,w,f⟩:=a.unit_part m n
  have z : l≠0:=by
    intro c
    rw [c,pow_zero,one_mul] at f
    exact a.impossible g (f.symm ▸ w) n
  have h₁ : y≠0:=fun q=>n (by rw [f,q,mul_zero])
  rw [f,LinePole.product e (pow_ne_zero _ a.ne) h₁,LinePole.power e a.ne] at r
  have y₀ : ratio Y y∈S:=by
    rw [ratio,div_eq_mul_inv]
    exact S.mul_mem (j _ o) w
  have l₁:=S.mul_mem (a.inverse_int _ z) (S.sub_mem r y₀)
  rw [add_sub_cancel_right,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr z)] at l₁
  exact ⟨_,l₁,(mul_div_cancel₀ _ a.ne).symm⟩

end
end Three.TurnPrime
