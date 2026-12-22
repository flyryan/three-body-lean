import ObliqueRates

/-! Exact substitution for a nonzero angular difference. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart S φ q) (d : Newton P S w D)
include h d


theorem scaled (p) :
    sky φ q.t (D p)=motion (P.map (φ.comp C)) q ((φ.comp C) w) (sky φ q.t p) := by
  let j := φ.comp C
  let W := P.map j
  let ω := j w
  let σ := sky φ q.t
  have u : Rule σ (σ ∘ D) := d.law.post σ
  have v : Rule σ (motion W q ω ∘ σ) := (Oblique.law W q ω).pre σ
  have law := Oblique.law W q ω
  have const (a) : σ (c a)=C (j a) := at_c _ _ _ _
  have edge := h.wedge_sky
  have b := h.pair_sky
  change σ P.wedge=_ at edge
  change σ P.pairing=_ at b
  have tu : σ U=C q.t*X := at_u _ _ _
  have tv : σ UV.V=C q.z*(C q.t*X) := by
    rw [←h.z];exact at_v _ _ _
  have x : j P.x=q.c := h.x
  have r : j P.r=q.t+q.z*q.c := h.r
  have g : j P.speed=W.speed := P.lift_speed _
  obtain ⟨a1,a2,a3,a4⟩ := h.rates
  obtain ⟨b1,b2,b3,b4⟩ := h.free_rates
  obtain ⟨d1,d2,d3,d4⟩ := partial_rates h
  obtain ⟨t,z⟩ := frozen W q ω
  suffices e : σ ∘ D=motion W q ω ∘ σ from congrFun e p
  apply h.model.uvExt u v
  · intro a m
    have l : W.lower q (j a)=0 := by
      have i (k) : q.p k (j a)=0 := h.base _ m k
      simp [Body.lower,Coordinates.pd,Coordinates.pt,Coordinates.ps,Coordinates.pz,i]
    have k : q.stream (j a)=0 := q.still (h.base _ m)
    have s : q.pd (j a)=0 := h.base a m 1
    rw [Function.comp_apply,Function.comp_apply,d.base _ m,map_zero,const,constant,k,l,s]
    simp
  · rw [Function.comp_apply,Function.comp_apply,d.dx,map_mul,edge,tu,const,constant,b1,a1,d1]
    simp only [map_zero,add_zero,map_pow]
    ring
  · rw [Function.comp_apply,Function.comp_apply,d.dr,map_mul,edge,tv,const,constant,b2,a2,d2]
    simp only [map_mul,map_zero,add_zero,map_pow]
    ring
  · rw [Function.comp_apply,Function.comp_apply,d.dy,map_sub,map_mul,map_mul,tv,map_add,b,const,
      const,const,const,r,g,constant,b3,a3,d3]
    simp only [ω,map_mul,map_pow,map_neg,map_add];ring
  · rw [Function.comp_apply,Function.comp_apply,d.dd,map_sub,map_mul,map_mul,tu,map_add,b,const,
      const,const,const,x,g,constant,b4,a4,d4]
    simp only [ω,map_mul,map_pow,map_neg,map_one];ring
  · have f : j P.fx=W.fx := P.lift_fx _
    rw [Function.comp_apply,Function.comp_apply,d.du,map_mul,map_neg,edge,const,f,tu,
      prodD law,t,variable_rate,rate,bend]
    simp only [map_mul,map_pow,map_sub,map_add];ring
  · have f : j P.fr=W.fr := P.lift_fr _
    rw [Function.comp_apply,Function.comp_apply,d.dv,map_mul,map_neg,edge,const,f,tv,
      prodD law,prodD law,z,t,variable_rate,rate,bend]
    simp only [map_mul,map_pow,map_sub,map_add,map_neg];ring

end
end Three.Oblique
