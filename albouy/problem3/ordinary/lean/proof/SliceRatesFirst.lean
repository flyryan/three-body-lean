import SliceRatesResolve

/-! The first horizontal change of P and its squared length. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

variable (y : Mixed.Curvature m g Q U N k)
  (u : Delta g D) (q : D ∘ Q=P+x • Q)
include y u q

lemma first_values :
    Oval.weight m g Q (D ∘ P)= -x*I ∧ Oval.weight m g t (D ∘ P)=0 ∧
    Oval.weight m g P (D ∘ P)=((1-k)*(x+1)+x)*(x*I) ∧
    Oval.weight m g B (D ∘ P)=s*(x*I) := by
  have w := first_axis f u q
  have spin : Sphere.spin m g Q (D ∘ Q)=0 := q.symm ▸ (Slice.first f).2
  have j := x_turn f u w q
  have v := q_pair f u
  rw [q,Oval.lin,Oval.coeff,Oval.sym m g Q P,f.pq,f.pp,mul_zero,add_zero,←neg_mul] at v
  have t₀ := t_pair f u
  rw [j,Oval.lin,neg_left,Oval.coeff,Oval.sym m g B P,Oval.sym m g t P,pb f,f.pt] at t₀
  refine ⟨v,by linear_combination t₀,?_,?_⟩
  · have e := horizontal f y u w spin (first_flat f) (Slice.first f)
    rw [Oval.lin,Oval.coeff,v,q,j] at e
    simp only [Oval.lin,Oval.coeff,neg_left,right_add,right_coeff,Oval.sym m g Q P,f.pq,
      f.size,f.pp,Oval.sym m g B P,pb f,bq f,Oval.sym m g t P,f.pt,Oval.sym m g t Q,qt f] at e
    linear_combination e
  have e := horizontal f y u w spin (bflat f) (Slice.second f)
  rw [q,j,Oval.lin,Oval.coeff,Oval.lin,neg_left,Oval.coeff,pb f,Oval.sym m g Q B,bq f,
    bb f,Oval.sym m g t B,bt f] at e
  linear_combination e

theorem first_derivative (p : P≠0) :
    D ∘ P= -x • Q+((1-k)*(x+1)+x) • P+s • B ∧ D x=2*(1-k)*x*(x+1) := by
  obtain ⟨a,b,j,l⟩ := first_values f y u q
  have e := resolve f p (flat_change u (first_axis f u q) f.flat)
    a (show Oval.weight m g t (D ∘ P)=(0:E)*I by rw [b,zero_mul]) j l
  rw [zero_smul,add_zero] at e
  refine ⟨e,?_⟩
  have i := norm_rate f u
  rw [size_rate f u,q,Oval.lin,Oval.coeff,f.pq,f.size,j] at i
  apply mul_right_cancel₀ (Slice.pos f).ne'
  linear_combination i

end
end Three.SliceRates
