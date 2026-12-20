import RoundPlane

/-! The ordinary tangent changes and the radius span the planar configurations. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o)
include v


omit [IsStrictOrderedRing E] in
lemma narrow_at : narrow m g Q :=
  fun a => v.rigid (a Q (radial_spin _ _ _))

omit [IsStrictOrderedRing E] in
lemma moved_flat (x : Moves g Q X) : Sphere.Flat o X := by
  obtain ⟨D,d,rfl⟩ := x
  exact flat_change d (v.still d) v.plane

lemma remove_spin (x : Sphere.Flat o X) (y : Moves g Q Y)
    (j : Sphere.spin m g Q Y≠0) :
    ∃ a : E, Sphere.spin m g Q (X-a • Y)=0 := by
  obtain ⟨i,k⟩ := Function.ne_iff.mp j
  have h := ratio (Umbilic.pos v.axis).ne' (flatSpin m g v.plane x)
    (flatSpin m g v.plane (moved_flat v y)) k
  refine ⟨Sphere.spin m g Q X i / Sphere.spin m g Q Y i,?_⟩
  rw [spinSub,spinScale]
  exact sub_eq_zero.mpr h

lemma reduce (x : Sphere.Flat o X) : ∃ t : E, Moves g Q (X-t • Q) := by
  obtain ⟨a,h⟩ := remove_spin v x v.toMotion.velocity v.spinning
  obtain ⟨b,t⟩ := modulo_radial v.toMotion v.rigid h
  refine ⟨b,?_⟩
  convert t.1.add (v.toMotion.velocity.scale a) using 1
  abel

lemma all_zero (x : Sphere.Flat o X) (h : Oval.weight m g X Q=0)
    (a : ∀ Y, Moves g Q Y → Oval.weight m g X Y=0) : X=0 := by
  obtain ⟨t,k⟩ := reduce v x
  have y := a _ k
  rw [right_sub,right_coeff,h,mul_zero,sub_zero] at y
  exact Classical.byContradiction (fun e => (Oval.positive m g e).ne' y)

lemma orthogonal (x : ∀ Y, allowed m g Q Y → Oval.weight m g X Y=0)
    (e : Moves g Q R) (k : Sphere.spin m g Q R≠0)
    (b : Oval.weight m g X R=0) :
    ∀ Y, Moves g Q Y → Oval.weight m g X Y=0 := by
  intro Y y
  obtain ⟨a,h⟩ := remove_spin v (moved_flat v y) e k
  have z := x _ ⟨y.sub (e.scale a),h⟩
  rwa [right_sub,right_coeff,b,mul_zero,sub_zero] at z

end
end Three.Round
