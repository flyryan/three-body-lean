import RightScaleConstraint

/-! The first-order equations have no direction even at equal tip masses. -/
namespace Three.RightScale
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


theorem eigen [CharZero K] (g : 4*B-5≠0)
    (v : α≠0 ∨ γ≠0) (m : 15*α+30*β+(8*B-40)*γ=0)
    (p : δ*α= -β+γ)
    (q : δ*β=2*β-4*(δ*α-2*α)-γ)
    (r : δ*γ=γ) : False := by
  by_cases n:γ=0
  · subst γ
    have a:=v.resolve_right (not_not.mpr rfl)
    have b : β= -α/2:=by linear_combination m/30
    subst β
    apply a
    linear_combination -(4/21)*q+(2/3)*p
  have e : δ=1:=mul_right_cancel₀ n (by simpa using r)
  subst δ
  have a : α=0:=by linear_combination -(p+q)/3
  subst α
  apply mul_ne_zero g n
  linear_combination m/2-15*p

end
end Three.RightScale
