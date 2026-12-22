import AxisChangeFinal

/-! Pairs of vectors perpendicular to the instantaneous plane. -/
namespace Three.Moment
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


def Vertical (o : V E) (W : Idx → E) := rotor o W=0

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma vert (i : o ⋆₃ o=1) (W : Idx → E) : Vertical o (AxesPlane.along o W) := by
  rw [Vertical,AxesPlane.along,AxesPlane.turn_add,turn_turn i (planar o W),add_neg_cancel]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.add (a : Vertical o X) (b : Vertical o Y) : Vertical o (X+Y) := by
  rw [Vertical,AxesPlane.turn_add,show rotor o X=0 from a,show rotor o Y=0 from b,add_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.sub (a : Vertical o X) (b : Vertical o Y) : Vertical o (X-Y) := by
  rw [Vertical,AxesPlane.turn_sub,show rotor o X=0 from a,show rotor o Y=0 from b,sub_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.smul (q : Vertical o W) (a : E) : Vertical o (a • W) := by
  rw [Vertical,AxesPlane.turn_scale,show rotor o W=0 from q,smul_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.change (q : Vertical o W) (u : Delta g D) (v : D ∘ o=0) :
    Vertical o (D ∘ W) := by
  rw [Vertical,←turn_rate u v,show rotor o W=0 from q,zeroV u.law]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.perp (m : Data) (g : ℝ →+* E) (q : Vertical o W) (Q : Idx → E) :
    o ⋆₃ Sphere.spin m g Q W=0 := by
  rw [←rotation_work,turn_skew,show rotor o W=0 from q,right_zero,neg_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Vertical.orth (m : Data) (g : ℝ →+* E) (i : o ⋆₃ o=1)
    (q : Vertical o W) (f : Sphere.Flat o R) : Oval.weight m g W R=0 := by
  have y := along_perp m g i f W
  rw [AxesPlane.along,show rotor o W=0 from q,show rotor o 0=0 by
    simpa only [zero_smul] using AxesPlane.turn_scale o W 0, add_zero] at y
  exact y

lemma detect (p : UnitAxis Q o) (q : Vertical o W) (h : Sphere.spin m g Q W=0) :
    W=0 := by
  by_contra w
  exact (Oval.positive m g w).ne' (q.orth m g p.axis (p.horizontal h))

lemma separate (p : UnitAxis Q o) (q : Vertical o W) (b : Vertical o X)
    (h : Sphere.spin m g Q W=Sphere.spin m g Q X) : W=X :=
  sub_eq_zero.mp (detect p (q.sub b) (by rw [spinSub,h,sub_self]))

end
end Three.Moment
