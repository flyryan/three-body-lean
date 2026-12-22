import ShapeChartField

/-! The scalar obstruction is unchanged by these algebraic terms. -/
namespace Three.ShapeChart
noncomputable section
open Three RatioLocal SpacePlace SpaceRows SpaceJet ShapeRoot
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E} {α τ : Base V}


open SpaceMap ZPlane
variable {ι : E →+* K} {U : K → K}
lemma chart [CharZero K] (g : Clock U (ι s)) (d : ∀ x,ι (D x)=U (ι x)) (h : Data G C) :
    Data g (transport ι C) := by
  constructor
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.α.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.β.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.γ.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.θ.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.K.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.L.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.p₂.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.p₁.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.p₀.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.q₁.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.q₀.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.t₁.image g d
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using h.t₀.image g d


theorem impossible [CharZero E] (q : Data G C) (m : SpaceRows.System C D r w x) : False := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨U,u,k⟩:=extend_rule i.injective (G.law.post i)
  have d (x : E) : i (D x) = U (i x):=(k x).symm
  exact closed (SpacePivot.suffice SpaceLimit.finite)
    (chart (SpaceMap.image G u d) d q) ((SpaceMap.system d).mpr m)

end
end Three.ShapeChart
