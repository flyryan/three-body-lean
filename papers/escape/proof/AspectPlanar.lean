import AspectIdentity

/-! Taking real and quarter-turned projections isolates an equality of two squared lengths. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H C P N : Idx → E}
  {o : V E} {L I : E → E} {k s z : E} {r f : Edge → E}


lemma lagrange {x : V E} (l : o ⋆₃ x=0) (u : V E) :
    (o ⋆₃ o)*(x ⋆₃ u)^2+(x ⋆₃ (o ×₃ u))^2=
      (o ⋆₃ o)*((x ⋆₃ x)*(u ⋆₃ u))-(x ⋆₃ x)*(o ⋆₃ u)^2 := by
  have f := cross_sq x (o ×₃ u)
  rw [double_cross,dot_comm x o,l,zero_smul,sub_zero,mul_dot,dot_mul,cross_sq] at f
  linear_combination f

lemma balance {x y u w : V E} (n : o ⋆₃ o≠0) (i : o ⋆₃ x=0) (j : o ⋆₃ y=0)
    (k : o ⋆₃ u=0) (l : o ⋆₃ w=0)
    (a : x ⋆₃ u+y ⋆₃ w=0) (b : x ⋆₃ (o ×₃ u)+y ⋆₃ (o ×₃ w)=0) :
    (x ⋆₃ x)*(u ⋆₃ u)=(y ⋆₃ y)*(w ⋆₃ w) := by
  have s := lagrange i u
  have t := lagrange j w
  rw [k,add_eq_zero_iff_eq_neg.mp a,add_eq_zero_iff_eq_neg.mp b] at s
  rw [l] at t
  apply mul_left_cancel₀ n
  linear_combination t-s

end
end Three.Aspect
