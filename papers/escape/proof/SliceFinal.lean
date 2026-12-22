import SliceBasic

/-! Four pairings determine a planar vector. -/
namespace Three.Slice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E}

variable (f : Shape m g Q N o t P B I x s)
include f

lemma first_live (e : P≠0) : P+x • Q≠0 := by
  have h : Oval.weight m g P (P+x • Q)=x*I := by
    rw [right_add,right_coeff,f.pp,f.pq,mul_zero,add_zero]
  intro z
  rw [z,right_zero] at h
  exact mul_ne_zero (positive f e).ne' (pos f).ne' h.symm

lemma transverse (e : P≠0) (a : E) : B≠a • (P+x • Q) := by
  have h : Oval.weight m g (a • (P+x • Q)) B=0 := by
    rw [Oval.coeff,Oval.lin,Oval.coeff,Oval.sym m g Q B,pb f,bq f,mul_zero,zero_add,mul_zero]
  intro z
  rw [←z,bb f] at h
  exact mul_ne_zero (positive f e).ne' (pos f).ne' h

theorem basis (e : P≠0) (y : allowed m g Q W) :
    ∃ a b : E, W=a • (P+x • Q)+b • B :=
  Dilation.pair f.p.triangle f.n.narrow (first f).2 (second f).2 (first f).1 (second f).1
    (first_live f e) (transverse f e) y.2 y.1

theorem vanishes (e : P≠0) (w : Sphere.Flat o W) (a : Oval.weight m g Q W=0)
    (b : Oval.weight m g t W=0) (c : Oval.weight m g P W=0) (d : Oval.weight m g B W=0) :
    W=0 := by
  have y : allowed m g Q W := by
    refine ⟨(f.n.tangent _).mpr ?_,?_⟩
    · rw [n_pair f w,a,b,c,mul_zero,sub_zero,sub_zero]
    rw [spin_planar m g f.p.axis f.p.plane w,←f.tq,b,zero_smul]
  obtain ⟨u,v,k⟩ := basis f e y
  by_contra r
  have z : Oval.weight m g (u • (P+x • Q)+v • B) W=0 := by
    rw [Oval.lin,Oval.coeff,Oval.lin,Oval.coeff,Oval.coeff,c,a,d,mul_zero,add_zero,
      mul_zero,mul_zero,add_zero]
  rw [←k] at z
  exact (Oval.positive m g r).ne' z

theorem determine (e : P≠0) (w : Sphere.Flat o W) (y : Sphere.Flat o Y)
    (a : Oval.weight m g Q W=Oval.weight m g Q Y)
    (b : Oval.weight m g t W=Oval.weight m g t Y)
    (c : Oval.weight m g P W=Oval.weight m g P Y)
    (d : Oval.weight m g B W=Oval.weight m g B Y) : W=Y := by
  apply sub_eq_zero.mp
  apply vanishes f e (w.diff y)
  · rw [right_sub,a,sub_self]
  · rw [right_sub,b,sub_self]
  · rw [right_sub,c,sub_self]
  rw [right_sub,d,sub_self]

end
end Three.Slice
