import LineIdentityFirst

/-! Reading the reversed mean fixes its constant term. -/
namespace Three.LineIdentity
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


omit [CharZero K] in
theorem back (h : Side P (reverseD D s) s⁻¹ (fun j => F j/s) b a)
    (e : avg F = form P.i s a b c (w:K) U V) (d : a+b≠0) :
    (a+b)*V=a*(U-2*a) := by
  obtain ⟨X,k⟩ := h.mean
  rw [avg_div,add_comm b a] at k
  let r := LineWall.cap a c (w:K)
  have v := h.localData.vanish
  have n : s≠0 := by simpa using h.localData.nz
  have t : Value P (1+s⁻¹) 1 := by simpa using P.one.add v
  have l := t.ne one_ne_zero
  have o : 1+s≠0 := by
    intro g
    apply l
    rw [show 1+s⁻¹=(1+s)/s by field_simp;ring,g,zero_div]
  have u := P.S.add_mem (P.constant (2*(b+c))) ((P.const r).div t one_ne_zero).reg
  have y : Reading P (logD (reverseD D s) s⁻¹) s⁻¹ (s⁻¹*(avg F/s)) (2*(a+b)) U V := by
    refine read_of_error h.localData k.leading ⟨_,u,?_⟩
    rw [e,form,show 1+s⁻¹=(1+s)/s by field_simp;ring]
    unfold r
    field_simp
    ring
  obtain ⟨_,rfl,m⟩ := LineAverage.unique k y
  rw [mul_comm]
  exact (eq_div_iff d).mp m.symm

end
end Three.LineIdentity
