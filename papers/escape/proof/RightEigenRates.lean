import RightScaleFinal

/-! First and third linearized equations at the remaining equilibrium. -/
namespace Three.RightEigen
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound RightScale
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero F]

lemma radial_rate (u₀ : LineTame.Data P H z) (q₀ : RightGerm.Table P z C A B)
    (m : SpaceRows.System C H r w x) (j₁ : Value P w (-2))
    (p₀ : Scale P H z r x t α γ δ) (v₀ : Value P ((w+2)/t) β) :
    δ*α= -β+γ := by
  have d:=RightScale.remove q₀.θ q₀.β p₀.small (by ring)
  have e:=((((q₀.α.value.sub j₁).mul p₀.radial).add
    (q₀.β.value.mul v₀)).add (q₀.γ.value.mul p₀.weight)).add d
  have o:Value P (H r/t) (-β+γ) := by
    convert e using 1
    · rw [m.first,radial]
      ring
    · ring
  exact (RightScale.rate u₀.law u₀.quiet p₀.nz p₀.radial p₀.log).unique o

lemma weight_rate (u₀ : LineTame.Data P H z)
    (m : SpaceRows.System C H r w x) (v₁ : Value P r 0) (j₁ : Value P w (-2))
    (p₀ : Scale P H z r x t α γ δ) :
    δ*γ=γ := by
  have e:=((v₁.sub ((two P).mul j₁)).sub (three P)).mul p₀.weight
  have o:Value P (H x/t) γ := by
    convert e using 1
    · rw [m.third]
      ring
    · ring
  exact (RightScale.rate u₀.law u₀.quiet p₀.nz p₀.weight p₀.log).unique o

end
end Three.RightEigen
