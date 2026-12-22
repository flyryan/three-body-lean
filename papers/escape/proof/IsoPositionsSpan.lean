import IsoPositionsVertical

/-! Construct an arbitrary planar position variation from two transverse directions. -/
namespace Three.IsoPositions
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} {W : E → E}


lemma transverse {p q : E} (n : u^2+v^2 ≠ 0) (h : p≠0 ∨ q≠0)
    (r : u*p+v*q=0) : u*q-v*p≠0 := by
  intro d
  rcases h with l|l
  · apply mul_ne_zero n l
    linear_combination u*r-v*d
  apply mul_ne_zero n l
  linear_combination v*r+u*d

theorem radial_pair (a : Law F) (l : Law W)
    (c : ∀ t, F t=0 → W t=0)
    (n : F x*W y-F y*W x≠0) :
    ∃ U, Law U ∧ (∀ t, F t=0 → U t=0) ∧ U x=x ∧ U y=y := by
  let A := (x*W y-y*W x)/(F x*W y-F y*W x)
  let B := (F x*y-F y*x)/(F x*W y-F y*W x)
  refine ⟨_,(a.scale A).plus (l.scale B),?_,?_,?_⟩
  · intro z h
    rw [c _ h,h,mul_zero,mul_zero,zero_add]
  · unfold A B
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff n]
    ring
  unfold A B
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff n]
  ring

theorem radial_one (l : Law W) (c : ∀ t, F t=0 → W t=0)
    (a : x≠0) (w : W x≠0) (h : W y=y/x*W x) :
    ∃ U, Law U ∧ (∀ t, F t=0 → U t=0) ∧ U x=x ∧ U y=y := by
  refine ⟨_,l.scale (x/W x),fun t v => by rw [c _ v,mul_zero],div_mul_cancel₀ _ w,?_⟩
  rw [h]
  field_simp

end
end Three.IsoPositions
