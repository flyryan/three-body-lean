import OvalPair

/-! An active differential point determines every polynomial identity of the ellipse. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {Z : E → E} {x y u v a c k : E}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma noSquare {p q : E} (n : a<0) (e : p*p-a*(q*q)=0) : p=0 ∧ q=0 := by
  have r := sub_eq_zero.mp e
  have b : q=0 := by
    by_contra k
    have j := mul_neg_of_neg_of_pos n (mul_self_pos.mpr k)
    exact (mul_self_nonneg p).not_gt (r.trans_lt j)
  rw [b,zero_mul,mul_zero] at r
  exact ⟨mul_self_eq_zero.mp r,b⟩

theorem transfer (d : Law Z) (p : Z a=0) (q : Z c=0) (s : 0<c)
    (e : y*y=a-c*(x*x)) (n : Z x≠0 ∨ Z y≠0)
    {r t : E} (j : Pair d.ker x y u v r t) (b : r=0) : t=0 := by
  obtain ⟨z,m,g⟩ := outside d p q s (first d p q e n)
  obtain ⟨P,U,Q,W,h,k,f,l⟩ := j
  obtain ⟨L,a₁,a₂⟩ := split h z
  obtain ⟨M,b₁,b₂⟩ := split k z
  have o : P= -(y*Q) := eq_neg_of_add_eq_zero_left (f.symm.trans b)
  have w : P*P-(a-c*(x*x))*(Q*Q)=0 := by rw [o,←e];ring
  have r₁ : Joint d.ker x z (a-c*(x*x)) (a-c*(z*z)) := remainder p q
  have h₁ := (diff (a₁.mul a₁) (r₁.mul (b₁.mul b₁))).special d (first d p q e n) w
  obtain ⟨o₁,o₂⟩ := noSquare g h₁
  rw [l,a₂.special d m o₁,b₂.special d m o₂,mul_zero,zero_add]

end
end Three.Oval
