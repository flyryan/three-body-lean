import LineEulerEquation

/-! Compare the global derivative with rational local orders at a central direction. -/
namespace Three.LineEuler
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V t w : K}
  {F X A : Fin (n+1) → E}


theorem at_place (l : Charts P.i D s) (r : ListEq P.i D s a b c X A F)
    (m : avg F=form P.i s a b c w U V)
    (u : LineTame.Data P (logD D (s-P.i t)) (s-P.i t))
    (o : t≠0) (p : 1+t≠0) (e : turn a b c t=0) :
    ∃ q : Fin (n+1) → ℚ,
      (∀ k, Value P ((s-P.i t)*ratio D (X k)) (q k:K)) ∧
      slope a b c t * ((avg q:ℚ):K) = LineBalance.first a b c t + 3*w*(a+c)/(1+t)^3 := by
  have Z (k) : ∃ q : ℚ, Value P ((s-P.i t)*ratio D (X k)) (q:K) := by
    rw [←ratio_logD]
    exact u.value (r k).gap
  choose q hq using Z
  refine ⟨q,hq,?_⟩
  have v := point_of_shift u.vanish
  have j := values hq
  rw [avg_mul,LineAverage.cast] at j
  have y := (v.direction o p u.nz e).mul j
  rw [←mul_assoc,div_mul_cancel₀ _ u.nz,force_identity l r m] at y
  have C := (((P.const (3*w)).mul ((P.const a).add (P.const c))).div
      ((P.one.add v).pow 3) (pow_ne_zero _ p))
  rw [map_mul,map_ofNat] at C
  exact y.unique ((v.force o p a b c).add C)

end
end Three.LineEuler
