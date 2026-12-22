import SliceRatesFirst

/-! The second horizontal change of P and its squared length. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

variable (y : Mixed.Curvature m g Q U N k)
  (u : Delta g D) (q : D ∘ Q=B)
include y u q

lemma second_values :
    Oval.weight m g Q (D ∘ P)=0 ∧ Oval.weight m g t (D ∘ P)= -x*I ∧
    Oval.weight m g P (D ∘ P)= -s*(x*I) ∧
    Oval.weight m g B (D ∘ P)=(1-k)*(x*I) := by
  have w := second_axis f u q
  have spin : Sphere.spin m g Q (D ∘ Q)=0 := q.symm ▸ (Slice.second f).2
  have j := y_turn f u w q
  have v := q_pair f u
  rw [q,Oval.sym m g B P,pb f,neg_zero] at v
  have t₀ := t_pair f u
  rw [j,f.pp,←neg_mul] at t₀
  refine ⟨v,t₀,?_,?_⟩
  · have e := horizontal f y u w spin (first_flat f) (Slice.first f)
    rw [Oval.lin,Oval.coeff,v,q,j,right_add,right_coeff,right_add,right_coeff,
      Oval.sym m g B P,pb f,bq f,f.pp,f.pq] at e
    linear_combination e
  have e := horizontal f y u w spin (bflat f) (Slice.second f)
  rw [q,j,pb f,bb f] at e
  linear_combination e

theorem second_derivative (p : P≠0) :
    D ∘ P= -x • t-s • P+(1-k) • B ∧ D x= -2*s*x := by
  obtain ⟨a,b,j,l⟩ := second_values f y u q
  have e := resolve f p (flat_change u (second_axis f u q) f.flat)
    (show Oval.weight m g Q (D ∘ P)=(0:E)*I by rw [a,zero_mul]) b j l
  rw [zero_smul,zero_add,neg_smul s,←sub_eq_add_neg] at e
  refine ⟨e,?_⟩
  have i := norm_rate f u
  rw [size_rate f u,q,bq f,j] at i
  apply mul_right_cancel₀ (Slice.pos f).ne'
  linear_combination i

end
end Three.SliceRates
