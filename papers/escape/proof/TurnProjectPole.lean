import TurnProjectProject

/-! A simple pole survives addition of an inverse square, even at a shared divisor. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


omit [CharZero E] in
lemma order (l : Local S u) (g : H∉S) : ∃ k, TurnPole.Pole S u H k := by
  have n:H≠0:=fun b=>g (b.symm ▸ S.zero_mem)
  obtain ⟨m,j⟩:=l.clear H
  obtain ⟨r,x,v,z,e⟩:=l.unit_part j (mul_ne_zero (pow_ne_zero _ l.ne) n)
  have s:r<m := by
    by_contra! q
    apply g
    rw [show H = u^(r-m)*x by
      apply mul_left_cancel₀ (pow_ne_zero m l.ne)
      rw [e,←mul_assoc,←pow_add,Nat.add_sub_of_le q]]
    exact S.mul_mem (S.pow_mem l.reg _) v
  have a : u^(m-r)*H=x := by
    apply mul_left_cancel₀ (pow_ne_zero r l.ne)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le s.le,e]
  exact ⟨m-r,Nat.sub_pos_of_lt s,n,a.symm ▸ v,by rw [a];exact z⟩

omit [CharZero E] in
lemma survives {h W : E} (l : Local S u) (v : Simple S u F)
    (e : h∈S) (b : x∈S) (p : x^2*W∈S) (q : (x^2*W)⁻¹∈S)
    (n : x^2*W≠0) : h+F+W∉S := by
  intro t
  have g : F+W∈S := by
    simpa only [add_assoc,add_sub_cancel_left] using S.sub_mem t e
  have d : u*W∈S := by
    simpa only [mul_add,add_sub_cancel_left] using S.sub_mem (S.mul_mem l.reg g) v.value
  rcases l.decide b with a|⟨r,j,w⟩
  · have i:x≠0:=fun y=>n (by rw [y];ring)
    have f:W∈S:=by
      have z:=S.mul_mem (S.pow_mem a 2) p
      rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 i)] at z
    have hF:F∈S:=by simpa only [add_sub_cancel_right] using S.sub_mem g f
    exact l.impossible ⟨F,hF,rfl⟩ v.inv (mul_ne_zero l.ne v.ne)
  apply l.impossible _ q n
  exact ⟨_,S.mul_mem (S.pow_mem j 2) d,by rw [w];ring⟩

end
end Three.TurnProject
