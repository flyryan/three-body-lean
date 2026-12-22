import RightScaleDenominator

/-! The scalar equation determines a finite scaled value for the other rate. -/
namespace Three.RightScale
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


lemma linear (j : 2*A=3) (q : RightGerm.Table P z C A B)
    (v : Value P r 0) (h : condition C r w x=0)
    (p : Scale P H z r x t α γ δ) [CharZero K] :
    ∃ β, Value P ((w+2)/t) β ∧ 15*α+30*β+(8*B-40)*γ=0 := by
  have f:=remove q.p₀ q.q₀ p.small (by linear_combination -3*j)
  have l:=((q.p₂.value.mul v).add q.p₁.value).sub ((two P).mul q.q₁.value)
  have y:=((q.q₁.value.mul v).add q.q₀.value)
  have n : -(A+6)*0+(39-16*A)≠0:=by
    rw [show -(A+6)*0+(39-16*A)=15 by linear_combination -8*j]
    norm_num
  have a:=(((l.mul p.radial).add f).add
    (((q.t₁.value.mul v).add q.t₀.value).mul p.weight)).neg.div y n
  have c:=y.ne n
  have de : (w+2)/t= -((C.p₂*r+C.p₁-2*C.q₁)*(r/t)+(C.p₀-2*C.q₀)/t+
      (C.t₁*r+C.t₀)*(x/t))/(C.q₁*r+C.q₀):=by
    rw [eq_div_iff c]
    unfold condition at h
    linear_combination (1/t)*h
  rw [← de] at a
  refine ⟨_,a,?_⟩
  have f₁ : A=3/2:=by linear_combination j/2
  rw [f₁]
  norm_num
  ring

lemma rate (l : Law H) (u : Quiet P H) (n : t≠0)
    (v : Value P (a/t) α) (p : Value P (H t/t) δ) :
    Value P (H a/t) (δ*α) := by
  have j:=u.small _ v.reg
  rw [div_eq_mul_inv,prodD l,LineResidue.inv l n] at j
  convert j.add (p.mul v) using 1
  · field_simp
    ring
  rw [zero_add]

end
end Three.RightScale
