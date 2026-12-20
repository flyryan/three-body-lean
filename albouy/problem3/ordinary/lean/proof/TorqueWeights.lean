import RoundFinal

/-! The top weight in a five-term identity with distinct constant dilation rates vanishes. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] {D : E → E}
  {p q r i h z w v x b y a c t : E}


lemma first (d : Law D) (p : D x=0) (l : D y=y) (m : D z=2*z)
    (n : D w=4*w) (f : D v=6*v) (e : x+y+z+w+v=0) [CharZero E] : v=0 := by
  have e₁ := congrArg D e
  simp only [d.add,p,l,m,n,f,d.zero,zero_add] at e₁
  have e₂ := congrArg D e₁
  have c₂ : D 2=0 := by rw [show (2:E)=1+1 by norm_num,d.add,d.one,zero_add]
  have c₄ : D 4=0 := by rw [show (4:E)=2+2 by norm_num,d.add,c₂,zero_add]
  have c₆ : D 6=0 := by rw [show (6:E)=4+2 by norm_num,d.add,c₄,c₂,zero_add]
  simp only [d.add,prodD d,c₂,c₄,c₆,l,m,n,f,d.zero,zero_mul,zero_add] at e₂
  have e₃ := congrArg D e₂
  simp only [d.add,prodD d,c₂,c₄,c₆,l,m,n,f,d.zero,zero_mul,zero_add] at e₃
  have e₄ := congrArg D e₃
  simp only [d.add,prodD d,c₂,c₄,c₆,l,m,n,f,d.zero,zero_mul,zero_add] at e₄
  apply mul_left_cancel₀ (by norm_num : (240:E)≠0)
  linear_combination e₄-7*e₃+14*e₂-8*e₁

lemma natural (d : Law D) (n : ℕ) : D n=0 := by
  induction n with
  | zero => rw [Nat.cast_zero,d.zero]
  | succ n h => rw [Nat.cast_succ,d.add,h,d.one,zero_add]

end
end Three.Torque
