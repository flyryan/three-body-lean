import RightPivotPole

/-! Descend the last two variables to the field containing the radial rate. -/
namespace Three.RightPivot
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpacePivot
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero F] [CharZero K]

theorem invertible (u : LineTame.Data P H z) (q : RightGerm.Table P z C A B)
    (g : Allowed A B) (l : ∀ t,ι (H t)=D (ι t))
    (m : SpaceRows.System (transport ι C) D (ι r) W X) : det C r ≠ 0 := by
  by_cases n:r∈P.S
  · obtain ⟨ρ,h⟩:=u.full r n
    intro v
    have k: first C H r=0:=by
      apply ι.injective
      rw [←(solve l m).1,v,map_zero,zero_mul]
    have f: Value P (det C r) 0:=v.symm ▸ P.zero
    have b:Value P (first C H r+2*det C r) 0:=by rw [v,k,mul_zero,add_zero];exact P.zero
    exact RightSolve.incompatible g (neg_eq_zero.mp ((RightPivot.det_value q h).unique f))
      ((RightPivot.first_value q h (u.quiet.small _ n)).unique b)
  exact RightPivot.at_pole q g n

theorem descend (u : LineTame.Data P H z) (q : RightGerm.Table P z C A B)
    (g : Allowed A B) (l : ∀ t,ι (H t)=D (ι t))
    (m : SpaceRows.System (transport ι C) D (ι r) W X) :
    ∃ w x : F, SpaceRows.System C H r w x :=
  ⟨_,_,recover l m (RightPivot.invertible u q g l m)⟩

end
end Three.RightPivot
