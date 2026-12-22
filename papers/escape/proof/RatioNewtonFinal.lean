import RatioNewtonCosine

/-! A fixed unequal ratio forces straightness in the original common-vertex coordinates. -/
namespace Three.RatioNewton
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


theorem Edges.straight (m : Edges D k u v r l w X Y U P)
    (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L) (ne : L≠1)
    (hl' : D L=0) (g : l=L*r)
    (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0) :
    X ×₃ Y=0 := by
  have n:=hl.ne'
  have h:=RatioRigid.straight hk hu hv hl ne m.constant.1 m.constant.2.1 m.constant.2.2
    hl' (m.motion n g hl') (div_ne_zero m.wz m.rx) (m.cosines n g)
    (by rw [cross_scaled,mul_dot,f,mul_zero])
    (by rw [cross_scaled,mul_dot,dot_mul,j,mul_zero,mul_zero])
  have k : (X ×₃ Y) ⋆₃ (X ×₃ Y)=0 := by
    rw [cross_sq,m.xx,m.yy,g]
    unfold angle at h
    have :=m.rx
    field_simp at h
    linear_combination h
  by_contra q
  exact (Umbilic.pos q).ne' k

end
end Three.RatioNewton
