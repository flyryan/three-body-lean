import SpaceChartEntries

/-! Under the stated force expansion the normalized mechanical equations are inconsistent. -/
namespace Three.SpaceChart
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead SpaceMatch
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


theorem inconsistent (b : Start g₀ η c A C M N n c₀ A₀ C₀)
    (v : Laws H c η A C M N ρ W x j U T) : False := by
  obtain ⟨α,β,γ,θ,K,L,f,q,t,h⟩:=SpaceMatch.choose b
  have a:=b.plus.read b.toStep
  have w:at0 g₀ (M+A*c) (n*C₀):=by
    convert b.trace.add (a.mul (b.angle.read b.toStep)) using 1
    linear_combination -b.balance
  exact SpaceLimit.impossible (entries h a (b.minus.read b.toStep) w b.rate) (equations v t)

end
end Three.SpaceChart
