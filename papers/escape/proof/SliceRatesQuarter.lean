import SliceRatesSlope

/-! Derivatives of the quarter-turned vector. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma turn_p : rotor o P= -B := by rw [f.bp,neg_neg]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma turn_b : rotor o B=P := by rw [f.bp,turn_neg,turn_turn f.p.axis f.flat,neg_neg]

variable (u : Delta g D) (w : D ∘ o=0)
include u w

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma first_b (e : D ∘ P= -x • Q+((1-k)*(x+1)+x) • P+s • B) :
    ∀ i, D (B i)=x*t i-s*P i+((1-k)*(x+1)+x)*B i := by
  intro i
  change (D ∘ B) i=_
  rw [b_rate f u w,e,AxesPlane.turn_add,AxesPlane.turn_add,AxesPlane.turn_scale,
    AxesPlane.turn_scale,AxesPlane.turn_scale,←f.tq,turn_p f,turn_b f]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma second_b (e : D ∘ P= -x • t-s • P+(1-k) • B) :
    ∀ i, D (B i)= -x*Q i-(1-k)*P i-s*B i := by
  intro i
  change (D ∘ B) i=_
  rw [b_rate f u w,e,AxesPlane.turn_add,AxesPlane.turn_sub,AxesPlane.turn_scale,
    AxesPlane.turn_scale,AxesPlane.turn_scale,turn_p f,turn_b f,f.tq,turn_turn f.p.axis f.p.plane]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma third_b (e : D ∘ P=(z+s) • P+(c-1) • B) :
    ∀ i, D (B i)=(1-c)*P i+(z+s)*B i := by
  intro i
  change (D ∘ B) i=_
  rw [b_rate f u w,e,AxesPlane.turn_add,AxesPlane.turn_scale,AxesPlane.turn_scale,turn_p f,turn_b f]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.SliceRates
