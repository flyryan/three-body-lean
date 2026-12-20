import SliceFinal

/-! Differentiate the decomposition of the normal along a plane slice. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma t_rate (u : Delta g D) (w : D ∘ o=0) : D ∘ t=rotor o (D ∘ Q) := by
  rw [f.tq,turn_rate u w]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma b_rate (u : Delta g D) (w : D ∘ o=0) : D ∘ B= -rotor o (D ∘ P) := by
  rw [f.bp,negV u.law,turn_rate u w]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma projection (u : Delta g D) (w : D ∘ o=0) (y : Sphere.Flat o W) :
    Oval.weight m g (D ∘ N) W =
      Oval.weight m g (D ∘ Q) W -
        (D s*Oval.weight m g t W+s*Oval.weight m g (D ∘ t) W) -
          Oval.weight m g (D ∘ P) W := by
  have a := congrArg (fun R => D ∘ R) f.form
  rw [within_rate u w,subV u.law,subV u.law,timesV u.law] at a
  rw [←within_pair m g f.p.axis y (D ∘ N),a,minus,minus,Oval.lin,Oval.coeff,Oval.coeff]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma q_pair (u : Delta g D) : Oval.weight m g Q (D ∘ P)= -Oval.weight m g (D ∘ Q) P := by
  have a := congrArg D (show Oval.weight m g Q P=0 by rw [Oval.sym,f.pq])
  rw [metric_rate m u,u.law.zero] at a
  linear_combination a

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma t_pair (u : Delta g D) : Oval.weight m g t (D ∘ P)= -Oval.weight m g (D ∘ t) P := by
  have a := congrArg D (show Oval.weight m g t P=0 by rw [Oval.sym,f.pt])
  rw [metric_rate m u,u.law.zero] at a
  linear_combination a

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma size_rate (u : Delta g D) : D I=2*Oval.weight m g (D ∘ Q) Q := by
  have l := congrArg D f.size
  rw [metric_rate m u,Oval.sym m g Q] at l
  linear_combination -l

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma norm_rate (u : Delta g D) :
    D x*I+x*D I=2*Oval.weight m g P (D ∘ P) := by
  have l := congrArg D f.pp
  rw [metric_rate m u,Oval.sym m g (D ∘ P),prodD u.law] at l
  linear_combination -l

end
end Three.SliceRates
