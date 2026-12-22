import RightEigenRates

/-! The second equation after division by the common scale. -/
namespace Three.RightEigen
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound RightScale
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero F]

lemma other (u₀ : LineTame.Data P H z) (q₀ : RightGerm.Table P z C A B)
    (m : SpaceRows.System C H r w x) (v₁ : Value P r 0) (j₁ : Value P w (-2))
    (p₀ : Scale P H z r x t α γ δ) (v₀ : Value P ((w+2)/t) β) :
    δ*β=2*β-4*(δ*α-2*α)-γ := by
  have a:=RightScale.rate u₀.law u₀.quiet p₀.nz p₀.radial p₀.log
  have b:=RightScale.rate u₀.law u₀.quiet p₀.nz v₀ p₀.log
  have e : H 2=0:=by simpa only [map_ofNat] using u₀.fixed 2
  rw [u₀.law.add,e,add_zero] at b
  have d : Value P 4 4:=by simpa using P.nat 4
  have k:=((d.mul v₁).mul p₀.radial).add ((((two P).neg.mul j₁).sub (two P)).mul v₀)
  have l:=(k.sub (d.mul (a.add (j₁.mul p₀.radial)))).add
    (((q₀.K.value.mul v₁).add q₀.L.value).mul p₀.weight)
  apply b.unique
  convert l using 1
  · rw [m.second,m.first]
    ring
  · ring

end
end Three.RightEigen
