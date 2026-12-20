import SliceRatesSecond

/-! The remaining direction determines two position scalars. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

variable (u : Delta g T) (q : T ∘ Q=t+s • Q)
include u q

lemma third_values :
    Oval.weight m g Q (T ∘ P)=0 ∧ Oval.weight m g t (T ∘ P)=0 := by
  have j := t_turn f u (third_axis f u q) q
  constructor
  · rw [q_pair f u,q,Oval.lin,Oval.coeff,Oval.sym m g t P,Oval.sym m g Q P,f.pt,f.pq]
    ring
  rw [t_pair f u,j,Oval.lin,neg_left,Oval.coeff,Oval.sym m g t P,Oval.sym m g Q P,f.pt,f.pq]
  ring

theorem third_derivative (p : P≠0) :
    ∃ z c, z∈base g Q ∧ c∈base g Q ∧
      T ∘ P=(z+s) • P+(c-1) • B ∧ T x=2*z*x := by
  have e : Basic g Q (T ∘ Q) := by rw [q];exact third_base f
  have a := basic_rate u e (pbase f)
  let z := Oval.weight m g P (T ∘ P)/(x*I)-s
  let c := Oval.weight m g B (T ∘ P)/(x*I)+1
  have k := (base g Q).mul_mem (bx f) (bI f)
  have b : x*I≠0 := mul_ne_zero (Slice.positive f p).ne' (Slice.pos f).ne'
  have y : Oval.weight m g P (T ∘ P)=(z+s)*(x*I) := by
    rw [show z+s=Oval.weight m g P (T ∘ P)/(x*I) from sub_add_cancel _ _,div_mul_cancel₀ _ b]
  have w : Oval.weight m g B (T ∘ P)=(c-1)*(x*I) := by
    rw [show c-1=Oval.weight m g B (T ∘ P)/(x*I) from add_sub_cancel_right _ _,div_mul_cancel₀ _ b]
  refine ⟨z,c,(base g Q).sub_mem ((base g Q).div_mem (basic_weight m (pbase f) a) k) (bs f),
    (base g Q).add_mem ((base g Q).div_mem (basic_weight m (bbase f) a) k) (base g Q).one_mem,?_,?_⟩
  · obtain ⟨t₁,t₂⟩ := third_values f u q
    have i := resolve f p (flat_change u (third_axis f u q) f.flat) (a:=0) (b:=0)
      (by rw [t₁,zero_mul]) (by rw [t₂,zero_mul]) y w
    simpa only [zero_smul,zero_add] using i
  have i := norm_rate f u
  rw [size_rate f u,q,Oval.lin,Oval.coeff,Oval.sym m g t Q,qt f,f.size,y] at i
  apply mul_right_cancel₀ (Slice.pos f).ne'
  linear_combination i

end
end Three.SliceRates
