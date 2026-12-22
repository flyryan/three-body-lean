import SpaceJetFinal

/-! Solving the linear test at the simultaneous origin bounds the reciprocal rate at the same scale. -/
namespace Three.SpaceSlope
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma remaining [CharZero (Base V)]
    (q : Table V D t C) (h : condition C r w x=0)
    (v : Scale V t τ w ω) (j : Read V r 0) :
    ∃ χ,Term V t 1 x χ := by
  have e : Term V t 0 r 0:=Term.plain j
  have i:=(((q.p₂.value.mul (e.mul e)).add (q.p₁.value.mul e)).add q.p₀.value).bump v.read
  have a:=((q.q₁.value.mul e).add q.q₀.value).mul (Term.byScale v.moving (t:=t))
  have b:=((q.t₁.value.mul e).add q.t₀.value)
  have u:=i.add a
  unfold Term at b u
  simp only [pow_zero,one_mul,mul_zero,zero_add] at b
  simp only [zero_add,pow_one] at u
  have n : C.t₁*r+C.t₀≠0:=fun p=>(by norm_num : (12:Base V)≠0) (b.vanish p)
  have l:=u.neg.mul (b.inv (by norm_num))
  
  have w₁ : t*x= -(t*(C.p₂*(r*r)+C.p₁*r+C.p₀+(C.q₁*r+C.q₀)*w))*(C.t₁*r+C.t₀)⁻¹ := by
    rw [←div_eq_mul_inv,eq_div_iff n]
    unfold condition at h
    linear_combination t*h
  rw [←w₁] at l
  exact ⟨_,Term.byScale l⟩

end
end Three.SpaceSlope
