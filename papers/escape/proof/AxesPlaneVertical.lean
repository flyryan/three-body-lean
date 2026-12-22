import AxesPlaneTurn

/-! Zero angular momentum changes are planar. The normal velocity component depends only on position. -/
namespace Three.AxesPlane
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma along_flat (i : o ⋆₃ o=1) (q : Sphere.Flat o X) : along o X=0 := by
  rw [along,turn_turn i q,add_neg_cancel]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma UnitAxis.triangle (p : UnitAxis Q o) : Ruler.x Q ×₃ Ruler.y Q≠0 :=
  fun e => p.det (by rw [e,zero_dot])

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma mix_flat (p : Sphere.Flat o Q) (a b c d : E) : Sphere.Flat o (mix Q a b c d) := by
  have h (x y : E) : o ⋆₃ (x • Ruler.x Q+y • Ruler.y Q)=0 := by
    rw [dot_add,dot_mul,dot_mul,p.1,p.2,mul_zero,mul_zero,add_zero]
  exact ⟨h a b,h c d⟩

lemma UnitAxis.horizontal (p : UnitAxis Q o) (e : Sphere.spin m g Q W=0) :
    Sphere.Flat o W := by
  obtain ⟨f,y⟩ := Rigidity.represent p.triangle e
  rw [y,Rigidity.pull]
  exact mix_flat p.plane _ _ _ _

lemma UnitAxis.basic_velocity (p : UnitAxis Q o) (v : Motion m g Q U A F Z) :
    Basic g Q (along o U) := by
  intro D d e
  have a := v.angular D d
  rw [spin_rate m d,e,Dilation.zero_left,zero_add] at a
  rw [along_rate d (p.basic g D d e),along_flat p.axis (p.horizontal a)]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma basic_weight (m : Data) (u : Basic g Q X) (v : Basic g Q Y) :
    Oval.weight m g X Y∈base g Q := by
  intro D d e
  rw [metric_rate m d,u D d e,v D d e,right_zero,Oval.sym m g 0 Y,right_zero,zero_add]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma basic_of_mem (v : ∀ i, X i∈base g Q) : Basic g Q X :=
  fun D d e => funext fun i => v i D d e

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma basic_rate (d : Delta g D) (u : Basic g Q (D ∘ Q)) (v : Basic g Q X) :
    Basic g Q (D ∘ X) := basic_of_mem fun i => FrameLaw.rate d u (v.at_mem i)

lemma UnitAxis.spin_basic (p : UnitAxis Q o) (v : Basic g Q X) :
    Basic g Q (rotor o X) := by
  intro D d e
  rw [turn_rate d (p.basic g D d e),v D d e]
  simpa only [zero_smul] using turn_scale o Q (0:E)

end
end Three.AxesPlane
