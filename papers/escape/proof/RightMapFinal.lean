import RightMapLaws

/-! The orthogonal system cannot have a nonzero weight over a field of characteristic zero. -/
namespace Three.RightMap
noncomputable section
open Three RatioLocal LineValue RightMass RightPhysical ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {ρ J U T W B : E} {ι : E →+* K} {L : K → K}


theorem impossible [CharZero E] (n : B≠0) (u : h≠0) (p : 2*B*a=3*h) (g : Allowed a h)
    (v : RightPhysical.System H t z B h ρ W x J U T) : False := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨U,u₁,k⟩:=extend_rule i.injective (v.2.2.2.2.clk.law.post i)
  have d (x : E) : i (H x) = U (i x):=(k x).symm
  exact RightClosed.impossible ((map_ne_zero i).mpr n) ((map_ne_zero i).mpr u)
    (by simpa only [map_mul,map_ofNat] using congrArg i p) ((RightMass.mapping i).mpr g)
    (map_system u₁ d v)

end
end Three.RightMap
