import SliceChoice

/-! The available tangents in each plane slice. -/
namespace Three.Slice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E}

variable (f : Shape m g Q N o t P B I x s)
include f

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma n_pair (j : Sphere.Flat o W) :
    Oval.weight m g N W=Oval.weight m g Q W-s*Oval.weight m g t W-Oval.weight m g P W := by
  rw [←within_pair m g f.p.axis j N,f.form,minus,minus,Oval.coeff]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma nt : Oval.weight m g N t= -s*I := by
  rw [n_pair f (tflat f),qt f,tt f,f.pt]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma np : Oval.weight m g N P= -x*I := by
  rw [n_pair f f.flat,Oval.sym m g Q P,Oval.sym m g t P,f.pq,f.pt,f.pp]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma nb : Oval.weight m g N B=0 := by
  rw [n_pair f (bflat f),Oval.sym m g Q B,Oval.sym m g t B,bq f,bt f,pb f]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma first : allowed m g Q (P+x • Q) := by
  constructor
  · apply (f.n.tangent _).mpr
    rw [right_add,right_coeff,np f,f.n.norm,f.size]
    ring
  rw [spinSum,spinScale,radial_spin,smul_zero,add_zero,spin_planar m g f.p.axis f.p.plane f.flat,
    ←f.tq,Oval.sym m g t P,f.pt,zero_smul]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma second : allowed m g Q B := by
  refine ⟨(f.n.tangent _).mpr (nb f),?_⟩
  rw [spin_planar m g f.p.axis f.p.plane (bflat f),←f.tq,Oval.sym m g t B,bt f,zero_smul]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma third : Moves g Q (t+s • Q) := by
  apply (f.n.tangent _).mpr
  rw [right_add,right_coeff,nt f,f.n.norm,f.size]
  ring

lemma positive (v : P≠0) : 0<x := by
  have h := Oval.positive m g v
  rw [f.pp] at h
  exact pos_of_mul_pos_left h (pos f).le

lemma independent (v : P≠0) (a b : E) (e : ∀ i, a*P i+b*B i=0) : a=0 ∧ b=0 := by
  have y : a • P+b • B=0 := funext fun i => e i
  have q : x*I≠0 := mul_ne_zero (positive f v).ne' (pos f).ne'
  have h (V : Idx → E) : a*Oval.weight m g P V+b*Oval.weight m g B V=0 := by
    rw [←Oval.coeff,←Oval.coeff,←Oval.lin,y,Oval.sym,right_zero]
  have i := h P
  have j := h B
  rw [Oval.sym m g B P,pb f,f.pp,mul_zero,add_zero] at i
  rw [pb f,bb f,mul_zero,zero_add] at j
  exact ⟨(mul_eq_zero.mp i).resolve_right q,(mul_eq_zero.mp j).resolve_right q⟩

end
end Three.Slice
