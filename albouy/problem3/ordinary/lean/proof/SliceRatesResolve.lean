import SliceRatesParts

/-! Invert the four mass pairings. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

lemma resolve (p : P≠0) (j : Sphere.Flat o W)
    (q : Oval.weight m g Q W=a*I) (v : Oval.weight m g t W=b*I)
    (y : Oval.weight m g P W=d*(x*I)) (z : Oval.weight m g B W=e*(x*I)) :
    W=a • Q+b • t+d • P+e • B := by
  apply determine f p j (flat_add (flat_add (flat_add (flat_scale f.p.plane _)
    (flat_scale (tflat f) _)) (flat_scale f.flat _)) (flat_scale (bflat f) _))
  · simp only [q,right_add,right_coeff,f.size,qt f,Oval.sym m g Q P,f.pq,Oval.sym m g Q B,bq f]
    ring
  · simp only [v,right_add,right_coeff,Oval.sym m g t Q,qt f,tt f,Oval.sym m g t P,f.pt,
      Oval.sym m g t B,bt f]
    ring
  · simp only [y,right_add,right_coeff,f.pq,f.pt,f.pp,pb f]
    ring
  simp only [z,right_add,right_coeff,bq f,bt f,Oval.sym m g B P,pb f,bb f]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma horizontal (k₀ : Mixed.Curvature m g Q U N k)
    (u : Delta g D) (w : D ∘ o=0) (q : Sphere.spin m g Q (D ∘ Q)=0)
    (j : Sphere.Flat o W) (y : allowed m g Q W) :
    Oval.weight m g W (D ∘ P)=
      (1-k)*Oval.weight m g (D ∘ Q) W-s*Oval.weight m g (D ∘ t) W := by
  have e := k₀.horizontal u q W y
  have l : Oval.weight m g t W=0 := by rw [f.tq,rotation_work,y.2,dot_zero]
  rw [projection f u w j,l,Oval.sym m g (D ∘ P) W] at e
  linear_combination -e

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma x_turn (u : Delta g D) (w : D ∘ o=0) (q : D ∘ Q=P+x • Q) :
    D ∘ t= -B+x • t := by
  rw [t_rate f u w,q,AxesPlane.turn_add,AxesPlane.turn_scale,f.bp,f.tq,neg_neg]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma y_turn (u : Delta g D) (w : D ∘ o=0) (q : D ∘ Q=B) :
    D ∘ t=P := by
  rw [t_rate f u w,q,f.bp,turn_neg,turn_turn f.p.axis f.flat,neg_neg]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma t_turn (u : Delta g D) (w : D ∘ o=0) (q : D ∘ Q=t+s • Q) :
    D ∘ t= -Q+s • t := by
  rw [t_rate f u w,q,AxesPlane.turn_add,AxesPlane.turn_scale,f.tq,turn_turn f.p.axis f.p.plane]

end
end Three.SliceRates
