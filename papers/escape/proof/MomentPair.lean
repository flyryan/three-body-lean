import MomentVertical

/-! A stationary angular moment determines both derivatives of the perpendicular pair. -/
namespace Three.Moment
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma equivariant (m : Data) (g : ℝ →+* E) (b : Vertical o W) (Q : Idx → E) :
    Sphere.spin m g (rotor o Q) W=o ×₃ Sphere.spin m g Q W := by
  have y (h : V E) : h ⋆₃ Sphere.spin m g (rotor o Q) W=h ⋆₃ (o ×₃ Sphere.spin m g Q W) := by
    rw [dot_cycle,←rotation_work,←rotation_work,←spin_commute,Oval.lin,
      turn_skew m g o (rotor h Q),show rotor o W=0 from b,right_zero,neg_zero,add_zero]
  funext i
  simpa only [dot_comm (unit i),dot_unit] using y (unit i)

structure Pair (m : Data) (g : ℝ →+* E) (Q : Idx → E) (o : V E)
    (W R : Idx → E) : Prop where
  first : Vertical o W
  second : Vertical o R
  quarter : Sphere.spin m g Q R= -(o ×₃ Sphere.spin m g Q W)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma pair (d : Delta g T) (q : T ∘ Q=rotor o Q) (a : T ∘ o=0)
    (b : Vertical o W) (e : T ∘ Sphere.spin m g Q W=0) :
    Pair m g Q o W (T ∘ W) := by
  refine ⟨b,b.change d a,?_⟩
  rw [spin_rate m d,q,equivariant m g b,add_comm,←eq_neg_iff_add_eq_zero] at e
  exact e

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Pair.cycle (i : o ⋆₃ o=1) (e : Pair m g Q o W R) :
    o ×₃ Sphere.spin m g Q R=Sphere.spin m g Q W := by
  rw [e.quarter,←neg_one_smul E (o ×₃ _),cross_scaled,double_cross,
    e.first.perp m g Q,i,zero_smul,one_smul,zero_sub,neg_one_smul,neg_neg]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Pair.next (d : Delta g T) (a : T ∘ o=0) (e : Pair m g Q o W R)
    (f : T ∘ Sphere.spin m g Q W=0) :
    T ∘ Sphere.spin m g Q R=0 := by
  rw [e.quarter,←neg_one_smul E (o ×₃ _),dif_smul d.law,d.law.neg,d.law.one,
    dif_cross d.law,a,f,zero_cross,cross_zero,add_zero,neg_zero,zero_smul,smul_zero,add_zero]

theorem harmonic (p : UnitAxis Q o) (d : Delta g T) (q : T ∘ Q=rotor o Q)
    (b : Vertical o W) (e : T ∘ Sphere.spin m g Q W=0) :
    Pair m g Q o W (T ∘ W) ∧ T ∘ (T ∘ W)= -W := by
  have a := p.stationary d (by rw [q];exact planar _ _)
  have v := pair d q a b e
  have u := pair d q a v.second (v.next d a e)
  refine ⟨v,separate (m:=m) (g:=g) p u.second (by rw [←neg_one_smul E W];exact b.smul _) ?_⟩
  rw [u.quarter,v.cycle p.axis,←neg_one_smul E W,spinScale,neg_one_smul]

end
end Three.Moment
