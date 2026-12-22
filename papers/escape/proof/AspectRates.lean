import AspectShift

/-! A change of just one of the two ratios. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


lemma quotient_rate (p : Rigidity.Newton m g Q r f) (d : Delta g D)
    (k : D ∘ Q=X-t • Q) (i : Edge) (e : B .z Q ⋆₃ B .z X=0) :
    D (r i/r .z)=Rigidity.radial (B i Q) (B i X)*(r i/r .z) := by
  have u := (p.positive .z).ne'
  have g := congrArg D (div_mul_cancel₀ (r i) u)
  rw [prodD d.law,subtract_rate p d k,subtract_rate p d k] at g
  have l : Rigidity.radial (B .z Q) (B .z X)=0 := by rw [Rigidity.radial,e,zero_div]
  rw [l] at g
  apply mul_right_cancel₀ u
  rw [mul_assoc,div_mul_cancel₀ _ u]
  have s := div_mul_cancel₀ (r i) u
  linear_combination g + t*s

def Vary (g : ℝ →+* E) (u v : E) := ∃ D, Delta g D ∧ D u≠0 ∧ D v=0

variable (v : Sheet m g Q U A F Z o)
include v
lemma vary (p : Rigidity.Newton m g Q r f) (i j : Edge) (b : Sphere.Flat o X)
    (a : B i Q ⋆₃ B i X≠0) (c : B j X=0) (e : B .z Q ⋆₃ B .z X=0) :
    Vary g (r i/r .z) (r j/r .z) := by
  obtain ⟨t,D,d,k⟩ := Round.reduce v b
  refine ⟨D,d,?_,?_⟩
  · rw [quotient_rate p d k i e,Rigidity.radial]
    exact mul_ne_zero (div_ne_zero a (p.distinct i))
      (div_ne_zero (p.positive i).ne' (p.positive .z).ne')
  rw [quotient_rate p d k j e,Rigidity.radial,c,dot_zero,zero_div,zero_mul]

end
end Three.Aspect
