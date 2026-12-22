import SpaceFixedGram

/-! The Newton force matrix has positive determinant. A nonstraight angle has positive squared sine. -/
namespace Three.SpaceFixed
noncomputable section
open Three RatioMotion RatioForces RatioLocal SpaceSpeeds
variable {E : Type} [Field E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma determinant (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L) (hs : 0<s) :
    0<aa k u v s*dd k u v L s-bb v L s*ee u L s := by
  have i : aa k u v s*dd k u v L s-bb v L s*ee u L s=
      (k+u+v)*(k/L^3+u/s^3+v/(L^3*s^3)) := by
    unfold aa dd bb ee
    field_simp
    ring
  rw [i]
  positivity

lemma sine (m : RatioMotion.Motion D X Y U P a b e d r c) (n : 1-c^2≠0) :
    0<1-c^2 := by
  have nz:=m.size
  have e : 0≤(X ×₃ Y) ⋆₃ (X ×₃ Y) := by
    generalize (X ×₃ Y)=N
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [cross_sq,m.xx,m.yy,m.xy,show r^2*r^2-(r^2*c)^2=r^4*(1-c^2) by ring] at e
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right e (show 0<r^4 by positivity)) n.symm

lemma nonsingular {B : E} (h : 0<B) (u : A=0 → δ=0 → False) :
    δ^2+A^2*B≠0 := by
  by_cases v : A=0
  · have n : δ≠0:=u v
    positivity
  positivity

end
end Three.SpaceFixed
