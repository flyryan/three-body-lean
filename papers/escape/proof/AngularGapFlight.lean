import PlanarGapFinal

/-! Flow on a fixed joint level in the planar position field. -/
namespace Three.AngularGap
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV Charted
variable {k K E : Type*} [Field k] [Field K] [Field E] {P : Body K}
  {S : Subring K} {ι : k →+* K} {σ : UV K →+* E} {F : E → E} {w : K}

structure Flight (P : Body K) (S : Subring K) (w : K) (σ : UV K →+* E) (F : E → E) : Prop where
  law : Law F
  spin : w∈S
  base : ∀ a∈S, F (σ (c a))=0
  dx : F (σ (c P.x))=σ U
  dr : F (σ (c P.r))=σ UV.V
  du : F (σ U)= -σ (c P.fx)
  dv : F (σ UV.V)= -σ (c P.fr)
  angular : σ (c P.x)*F (σ (c P.y))+σ (c P.r)*F (σ (c P.d))=
    σ (c P.y)*σ U+σ (c P.d)*σ UV.V+σ (c w)
  energy : σ U*F (σ (c P.y))+σ UV.V*F (σ (c P.d))=σ (c P.speed)

namespace Flight
variable (s : Flight P S w σ F)
include s

lemma torque : F (σ P.wedge)=σ (c P.torque) := by
  rw [wedge,map_sub,map_mul,map_mul,s.law.sub,prodD s.law,prodD s.law,
    s.dx,s.dr,s.du,s.dv,Body.torque,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul]
  ring

lemma determinant [CharZero K] (M : P.Model S) : σ P.wedge≠0 := by
  intro e
  apply (map_ne_zero_iff _ (σ.comp c).injective).mpr M.torque_ne
  rw [RingHom.comp_apply,←s.torque,e,s.law.zero]

lemma derive [CharZero K] (M : P.Model S) {D} (d : Newton P S w D) (p : UV K) :
    σ (D p)=σ P.wedge*F (σ p) := by
  have x : Rule σ (σ ∘ D) := d.law.post σ
  have y : Rule σ (fun p => σ P.wedge*F (σ p)) := (s.law.pre σ).scale _
  suffices b : (σ ∘ D)=fun f => σ P.wedge*F (σ f) from congrFun b p
  apply M.uvExt x y
  · intro a u;simp only [Function.comp_apply,d.base a u,map_zero,s.base a u,mul_zero]
  · rw [Function.comp_apply,d.dx,s.dx,map_mul]
  · rw [Function.comp_apply,d.dr,s.dr,map_mul]
  · rw [Function.comp_apply,d.dy]
    simp only [map_sub,map_mul,wedge,pairing,map_add]
    linear_combination σ UV.V*s.angular - σ (c P.r)*s.energy
  · rw [Function.comp_apply,d.dd]
    simp only [map_sub,map_mul,wedge,pairing,map_add]
    linear_combination σ (c P.x)*s.energy - σ U*s.angular
  · rw [Function.comp_apply,d.du,map_mul,map_neg,s.du];ring
  · rw [Function.comp_apply,d.dv,map_mul,map_neg,s.dv];ring
end Flight

end
end Three.AngularGap
