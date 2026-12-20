import AxesPlaneFinal

/-! Decompose the planar projection of the normal. -/
namespace Three.Slice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E}


structure Shape (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E)
    (t P B : Idx → E) (I x s : E) : Prop where
  n : FullNormal.Normal m g Q N
  p : UnitAxis Q o
  size : Oval.weight m g Q Q=I
  tq : t=rotor o Q
  bp : B= -rotor o P
  form : within o N=Q-s • t-P
  flat : Sphere.Flat o P
  pq : Oval.weight m g P Q=0
  pt : Oval.weight m g P t=0
  pp : Oval.weight m g P P=x*I

theorem choice (n : FullNormal.Normal m g Q N) (p : UnitAxis Q o) :
    ∃ t P B I x s, Shape m g Q N o t P B I x s := by
  let t := rotor o Q
  let I := Oval.weight m g Q Q
  let s := -Oval.weight m g N t/I
  let P := Q-s • t-within o N
  have r : Sphere.Flat o t := planar _ _
  have e : Oval.weight m g t t=I := isometry m g p.axis p.plane Q
  have u : Oval.weight m g Q t=0 := Torque.perpendicular _ _ _ _
  have v : I≠0 := n.size.ne'
  have l : s*I= -Oval.weight m g N t := div_mul_cancel₀ _ v
  refine ⟨t,P,-rotor o P,I,Oval.weight m g P P/I,s,n,p,rfl,rfl,rfl,?_,
    (p.plane.diff (flat_scale r s)).diff (within_flat _ _),?_,?_,(div_mul_cancel₀ _ v).symm⟩
  · dsimp only [P]
    abel
  · dsimp only [P]
    rw [minus,minus,Oval.coeff,Oval.sym m g t Q,u,mul_zero,within_pair m g p.axis p.plane,
      n.norm,sub_zero,sub_self]
  dsimp only [P]
  rw [minus,minus,Oval.coeff,u,e,l,within_pair m g p.axis r]
  ring

variable (f : Shape m g Q N o t P B I x s)
include f

lemma pos : 0<I := f.size ▸ f.n.size

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma tflat : Sphere.Flat o t := f.tq.symm ▸ planar _ _

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bflat : Sphere.Flat o B := by
  rw [f.bp,←neg_one_smul E]
  exact flat_scale (planar _ _) _

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma qt : Oval.weight m g Q t=0 := by rw [f.tq,Torque.perpendicular]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma tt : Oval.weight m g t t=I := by rw [f.tq,isometry m g f.p.axis f.p.plane,f.size]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bq : Oval.weight m g B Q=0 := by
  rw [f.bp,neg_left,turn_skew,←f.tq,f.pt,neg_zero,neg_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bt : Oval.weight m g B t=0 := by
  rw [f.bp,f.tq,neg_left,isometry m g f.p.axis f.flat,f.pq,neg_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma pb : Oval.weight m g P B=0 := by rw [f.bp,neg_right,Torque.perpendicular,neg_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bb : Oval.weight m g B B=x*I := by
  rw [f.bp,neg_left,neg_right,neg_neg,isometry m g f.p.axis f.flat,f.pp]

end
end Three.Slice
