import PoleEdgeFinal

/-! The two longer clock differences reverse the signed product of gaps. -/
namespace Three.PoleTriangle
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair PoleEdge
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 

structure Clock (a b c x y : ℝ) : Prop where
  left : 0 < x
  right : 0 < y
  diff : b ≠ a
  mean : (x+y)*c = x*a + y*b

lemma Clock.right_shift (e : Clock a b c x y) :
    shift3 b c y (x+y) = -shift3 a b x y := by
  unfold shift3
  linear_combination y*e.mean

lemma Clock.left_shift (e : Clock a b c x y) :
    shift3 c a (x+y) x = -shift3 a b x y := by
  unfold shift3
  linear_combination -x*e.mean

lemma Clock.nz (e : Clock a b c x y) : shift3 a b x y ≠ 0 :=
  mul_ne_zero (mul_ne_zero e.left.ne' e.right.ne') (sub_ne_zero.mpr e.diff)

lemma Clock.cb (e : Clock a b c x y) : c≠b := by
  intro z
  have u:= e.right_shift
  rw [z,shift3,sub_self,mul_zero] at u
  exact neg_ne_zero.mpr e.nz u.symm

lemma Clock.ac (e : Clock a b c x y) : a≠c := by
  intro z
  have u:= e.left_shift
  have t : shift3 c a (x+y) x=0 := by rw [shift3,z,sub_self,mul_zero]
  exact neg_ne_zero.mpr e.nz (u.symm.trans t)

end
end Three.PoleTriangle
