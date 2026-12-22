import PhasePairUnit

/-! The infinitesimal angular variation with a fixed time constant field. -/
namespace Three.PhasePair
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z ω a b : E}


def Rotates (F : E → E) (x y u v a b : E) :=
  ∃ W, Law W ∧ (∀ r,F r=0 → W r=0) ∧ W x=0 ∧ W y=0 ∧
    W u=0 ∧ W v=0 ∧ W a= -b ∧ W b=a

theorem closed [IsAlgClosed E] (m : TurnShape.State F x y u v d α β γ P Q)
    (t : TurnAway.Axis P Q) (p : 0<e) (r : β/α=c e) (f : ∀ a,F (c a)=0)
    (w : ω∈base F x y) (n : ω≠0)
    (s : a^2+b^2=1) (j : F a= -ω*b) (h : F b=ω*a) : Rotates F x y u v a b := by
  obtain ⟨I,i⟩:=IsAlgClosed.exists_pow_nat_eq (-1:E) zero_lt_two
  have k:=fixed m.law i
  have ni : I≠0:=fun z=>by simp [z] at i
  obtain ⟨W,l,k,d₁,d₂,d₃,d₄,z⟩:=PhaseSpin.vary m t p r f i k
    ((base F x y).mul_mem (constant x y k) w) (mul_ne_zero ni n) (ne i s) (rate m.law i j h)
  refine ⟨_,l.scale (I*a-b),fun y e=>?_,?_,?_,?_,?_,normalize l i s z⟩
  · rw [k _ e,mul_zero]
  · rw [d₁,mul_zero]
  · rw [d₂,mul_zero]
  · rw [d₃,mul_zero]
  rw [d₄,mul_zero]

end
end Three.PhasePair
