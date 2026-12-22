import SpaceMapRational

/-! Ring embeddings transport the complete row, including its thirteen prescribed residues. -/
namespace Three.SpaceMap
noncomputable section
open Three RatioLocal SpaceRows Polynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {ι : E →+* K} {U : K → K} {C : SpaceRows.Row E}

def transport (ι : E →+* K) (C : SpaceRows.Row E) : SpaceRows.Row K :=
  ⟨ι C.α,ι C.β,ι C.γ,ι C.θ,ι C.K,ι C.L,ι C.p₂,ι C.p₁,ι C.p₀,ι C.q₁,ι C.q₀,ι C.t₁,ι C.t₀⟩

lemma chart [CharZero K] (g : Clock U (ι s)) (d : ∀ x,ι (D x)=U (ι x)) (h : SpaceRows.Chart G C) :
    SpaceRows.Chart g (transport ι C) := by
  constructor
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.α
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.β
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.γ
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.θ
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.K
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.L
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.p₂
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.p₁
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.p₀
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.q₁
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.q₀
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.t₁
  · simpa only [transport,map_zero,map_neg,map_one,map_ofNat] using rational g d h.t₀

lemma system (d : ∀ x,ι (D x)=U (ι x)) :
    SpaceRows.System (transport ι C) U (ι r) (ι w) (ι x) ↔ SpaceRows.System C D r w x := by
  constructor
  · intro m
    constructor
    · apply ι.injective
      simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using m.first
    · apply ι.injective
      simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using m.second
    · apply ι.injective
      simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using m.third
    · apply ι.injective
      simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using m.test
    · exact (map_ne_zero ι).mp m.active
  intro m
  constructor
  · simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using congrArg ι m.first
  · simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using congrArg ι m.second
  · simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using congrArg ι m.third
  · simpa only [radial,condition,transport,map_add,map_mul,map_sub,map_neg,map_zero,map_pow,map_ofNat,d] using congrArg ι m.test
  · exact (map_ne_zero ι).mpr m.active

end
end Three.SpaceMap
