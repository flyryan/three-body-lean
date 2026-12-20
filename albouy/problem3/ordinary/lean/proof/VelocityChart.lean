import VelocityRates

/-! Exact intertwining between the scaled Newtonian derivative
on the two velocity variables and the polynomial radial parameter. -/
namespace Three.ZPlane.Body.PlanarChart
noncomputable section
open Polynomial UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
  {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
  {D : UV K → UV K} (h : P.PlanarChart S φ q) (d : P.Scaled S D)
include h d

theorem scaled (p) :
    sky φ q.t (D p)=(P.map (φ.comp C)).spin q (sky φ q.t p) := by
  let j := φ.comp C
  let W := P.map j
  let σ := sky φ q.t
  have u : Rule σ (σ ∘ D) := d.law.post σ
  have v : Rule σ (W.spin q ∘ σ) := (W.spinLaw q).pre σ
  have law := W.spinLaw q
  have const (a) : σ (c a)=C (j a) := at_c _ _ _ _
  have w := h.wedge_sky
  have b := h.pair_sky
  change σ P.wedge=_ at w
  change σ P.pairing=_ at b
  have tu : σ U=C q.t*X := at_u _ _ _
  have tv : σ UV.V=C q.z*(C q.t*X) := by
    rw [←h.z];exact at_v _ _ _
  have x : j P.x=q.c := h.x
  have r : j P.r=q.t+q.z*q.c := h.r
  have g : j P.speed=W.speed := P.lift_speed _
  obtain ⟨a1,a2,a3,a4⟩ := h.rates
  obtain ⟨b1,b2,b3,b4⟩ := h.free_rates
  obtain ⟨-,-,tc,zc,-⟩ := lower_coords (q:=q) W
  have dt : q.stream q.t=0 := by norm_num [Coordinates.t,q.along]
  have dz : q.stream q.z=0 := by norm_num [Coordinates.z,q.along]
  have t : W.spin q (C q.t)=C (q.c*q.t*W.bend q) := by
    rw [spin_C,dt,tc,map_zero,mul_zero,zero_add]
  have z : W.spin q (C q.z)=C (-(q.t*W.bend q)) := by
    rw [spin_C,dz,zc,map_zero,mul_zero,zero_add]
  suffices e : σ ∘ D=W.spin q ∘ σ from congrFun e p
  apply h.model.uvExt u v
  · intro a m
    have l : W.lower q (j a)=0 := by
      have i (k) : q.p k (j a)=0 := h.base _ m k
      simp [lower,Coordinates.pd,Coordinates.pt,Coordinates.ps,Coordinates.pz,i]
    have k : q.stream (j a)=0 := q.still (h.base _ m)
    rw [Function.comp_apply,Function.comp_apply,d.base _ m,map_zero,const,spin_C,k,l]
    simp
  · rw [Function.comp_apply,Function.comp_apply,d.dx,map_mul,w,tu,const,spin_C,b1,a1]
    simp only [map_zero,add_zero,map_pow]
    ring
  · rw [Function.comp_apply,Function.comp_apply,d.dr,map_mul,w,tv,const,spin_C,b2,a2]
    simp only [map_mul,map_zero,add_zero,map_pow]
    ring
  · rw [Function.comp_apply,Function.comp_apply,d.dy,map_sub,map_mul,map_mul,tv,b,
      const,const,const,r,g,spin_C,b3,a3]
    simp only [map_mul,map_pow,map_neg,map_add];ring
  · rw [Function.comp_apply,Function.comp_apply,d.dd,map_sub,map_mul,map_mul,tu,b,
      const,const,const,x,g,spin_C,b4,a4]
    simp only [map_mul,map_pow,map_neg];ring
  · have f : j P.fx=W.fx := P.lift_fx _
    rw [Function.comp_apply,Function.comp_apply,d.du,map_mul,map_neg,w,const,f,tu,
      prodD law,t,spin_X,rate,bend]
    simp only [map_mul,map_pow,map_sub,map_add];ring
  · have f : j P.fr=W.fr := P.lift_fr _
    rw [Function.comp_apply,Function.comp_apply,d.dv,map_mul,map_neg,w,const,f,tv,
      prodD law,prodD law,z,t,spin_X,rate,bend]
    simp only [map_mul,map_pow,map_sub,map_add,map_neg];ring

end
end Three.ZPlane.Body.PlanarChart
