import SpacePivotPole

/-! The remaining rates and all three equations now descend to one finite extension. -/
namespace Three.SpacePivot
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame 
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero F] [CharZero K]

lemma invertible (u : Data P H z) (q : Table P C)
    (l : ∀ t,ι (H t)=D (ι t))
    (m : SpaceRows.System (transport ι C) D (ι r) W X) : det C r ≠ 0 := by
  by_cases n:r∈P.S
  · obtain ⟨ρ,h⟩:=u.full r n
    intro v
    have k: first C H r=0:=by
      apply ι.injective
      rw [←(solve l m).1,v,map_zero,zero_mul]
    have g: Value P (det C r) 0:=v.symm ▸ P.zero
    have f: Value P (first C H r) 0:=k.symm ▸ P.zero
    have a:=(det_value q h).unique g
    have b:=(first_value q h (u.quiet.small _ n)).unique f
    have o : ρ^2=(1:K)^2:=by linear_combination -b/12
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp o with e|e <;> rw [e] at a <;> norm_num at a
  exact at_pole q n

/-- Here all three rates finally belong to the same valued field. -/
def FiniteCase : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]
    {P : LineValue.Point K F} {z r w x : F} {H : F → F} {R : SpaceRows.Row F},
    LineTame.Data P H z → Table P R → SpaceRows.System R H r w x → False

theorem suffice (a : FiniteCase) : SpaceLift.Local := by
  intro E F K _ _ _ _ _ P z y H R i w x D h q l m
  exact a h q (recover l m (invertible h q l m))

end
end Three.SpacePivot
