import RightClosedFinal

/-! Transport the scalar equations with their derivative to an extension. -/
namespace Three.RightMap
noncomputable section
open Three RatioLocal LineValue RightMass RightPhysical ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {ρ J U T W B : E} {ι : E →+* K} {L : K → K}


lemma map_laws (g : Law L) (d : ∀ x,ι (H x)=L (ι x))
    (v : RightGram.Laws H t ρ W x a b e f J U T) :
    RightGram.Laws L (ι t) (ι ρ) (ι W) (ι x) (ι a) (ι b) (ι e) (ι f) (ι J) (ι U) (ι T) := by
  refine ⟨SpaceMap.image v.clk g d,(map_ne_zero ι).mpr v.nz,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.weight
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.radial
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.other
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.spin
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.linear
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.first
  · simpa only [d,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,map_neg,map_sub,map_div₀]
      using congrArg ι v.second

lemma map_system [CharZero E] [CharZero K] (g : Law L) (d : ∀ x,ι (H x)=L (ι x))
    (v : RightPhysical.System H t z B h ρ W x J U T) :
    RightPhysical.System L (ι t) (ι z) (ι B) (ι h) (ι ρ) (ι W) (ι x) (ι J) (ι U) (ι T) := by
  obtain ⟨k,l,n,p,r⟩:=v
  refine ⟨by rw [←d,k,map_zero],by rw [←d,l,map_zero],(map_ne_zero ι).mpr n,?_,?_⟩
  · simpa only [map_add,map_one,map_pow] using congrArg ι p
  simpa only [RightPhysical.left,RightPhysical.mix,RightPhysical.right,RightPhysical.cross,
    map_add,map_mul,map_pow,map_one,map_neg,map_sub,map_div₀] using map_laws g d r

end
end Three.RightMap
