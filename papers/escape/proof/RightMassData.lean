import RightFieldFinal

/-! Record only nonzero constants to allow extension of the coefficient field. -/
namespace Three.RightMass
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


def check (a h : E) :=
  54*a^3-48*a^2*h+1302*a^2-22*a*h^2-551*a*h+6842*a-177*h^2+222*h-12156

structure Allowed (a h : E) : Prop where
  lead : 3*a+h-2≠0
  cubic : check a h≠0
  three : a-3≠0
  first : 20-15*a+2*h≠0
  second : 20+2*h≠0
  third : 33*a+56*h-7≠0
  last : 2*a=3 → 4*h-5≠0

theorem mapping (i : E →+* K) : Allowed (i a) (i h) ↔ Allowed a h := by
  have m : i (check a h)=check (i a) (i h):=by
    simp only [check,map_sub,map_add,map_mul,map_pow,map_ofNat]
  have e (x : E) : i x≠0 ↔ x≠0:=map_ne_zero i
  have g : 2*i a=3 ↔ 2*a=3:=by
    simpa only [map_mul,map_ofNat] using (i.injective.eq_iff : i (2*a)=i 3 ↔ 2*a=3)
  constructor
  · rintro ⟨l,c,t,u,v,w,j⟩
    refine ⟨?_,?_,?_,?_,?_,?_,fun f=>?_⟩
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using l
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using c
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using t
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using u
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using v
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using w
    · apply (e _).mp
      simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (j (g.mpr f))
  rintro ⟨l,c,t,u,v,w,j⟩
  refine ⟨?_,?_,?_,?_,?_,?_,fun f=>?_⟩
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr l
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr c
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr t
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr u
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr v
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr w
  · simpa only [map_sub,map_add,map_mul,map_ofNat,m] using (e _).mpr (j (g.mp f))

end
end Three.RightMass
