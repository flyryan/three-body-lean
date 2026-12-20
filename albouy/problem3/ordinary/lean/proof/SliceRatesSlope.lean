import SliceRatesThird

/-! The mixed derivatives of the rotation coordinate. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

variable (v : Delta g T) (r₀ : T ∘ Q=t+s • Q) (u : Delta g D)
include v r₀ u

lemma slope (w : D ∘ o=0) (a : Oval.weight m g t (D ∘ Q)=0) :
    D s*I=Oval.weight m g (T ∘ P) (D ∘ Q)-2*s*Oval.weight m g Q (D ∘ Q)+
    Oval.weight m g (D ∘ t) P+s*Oval.weight m g (D ∘ Q) P := by
  have l := third_axis f v r₀
  have y := f.p.iff_flat v |>.mp l
  have z := f.p.iff_flat u |>.mp w
  have j := f.n.exchange u v
  rw [projection f u w y,projection f v l z,Oval.sym m g (D ∘ Q) (T ∘ Q),a] at j
  have k : Oval.weight m g (D ∘ t) (T ∘ Q)=Oval.weight m g Q (D ∘ Q) := by
    rw [r₀,right_add,right_coeff,t_rate f u w,turn_skew m g o (D ∘ Q) Q,
      ←f.tq,Oval.sym m g (D ∘ Q) t,a,neg_zero,mul_zero,add_zero,f.tq,isometry m g f.p.axis z,Oval.sym]
  have b : Oval.weight m g (T ∘ t) (D ∘ Q)= -Oval.weight m g Q (D ∘ Q) := by
    rw [t_turn f v l r₀,Oval.lin,neg_left,Oval.coeff,a,mul_zero,add_zero]
  rw [k,b,r₀,right_add,right_coeff,right_add,right_coeff,tt f,Oval.sym m g t Q,qt f,
    Oval.sym m g (D ∘ P) t,Oval.sym m g (D ∘ P) Q,t_pair f u,q_pair f u] at j
  linear_combination -j

theorem first_s (h : T ∘ P=(z+s) • P+(c-1) • B) (q : D ∘ Q=P+x • Q) :
    D s=x*z := by
  have w := first_axis f u q
  have a := slope f v r₀ u w (by
    rw [q,right_add,right_coeff,Oval.sym m g t P,Oval.sym m g t Q,f.pt,qt f,mul_zero,add_zero])
  rw [h,x_turn f u w q,q] at a
  simp only [Oval.lin,Oval.coeff,neg_left,right_add,right_coeff,Oval.sym m g Q P,
    Oval.sym m g B P,Oval.sym m g t P,f.pq,f.size,f.pp,f.pt,pb f,bq f] at a
  apply mul_right_cancel₀ (Slice.pos f).ne'
  linear_combination a

theorem second_s (h : T ∘ P=(z+s) • P+(c-1) • B) (q : D ∘ Q=B) :
    D s=x*c := by
  have w := second_axis f u q
  have a := slope f v r₀ u w (by rw [q,Oval.sym m g t B,bt f])
  rw [h,y_turn f u w q,q,Oval.lin,Oval.coeff,Oval.coeff,pb f,bb f,Oval.sym m g Q B,bq f,
    f.pp,Oval.sym m g B P,pb f] at a
  apply mul_right_cancel₀ (Slice.pos f).ne'
  linear_combination a

end
end Three.SliceRates
