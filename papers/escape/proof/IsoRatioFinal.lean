import IsoRatioPass

/-! The shape and the normalized squared area speed are independent over all constants of motion. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E}


variable [CharZero E]

theorem vary (m : Motion c e F x y u v R α γ) (j : area x y u v≠0) :
    ∃ W, Law W ∧ (∀ t, F t=0 → W t=0) ∧ W R=0 ∧ W (y/x)=0 ∧
      W (size α γ x (area x y u v))=1 := by
  have h (t) : clock F x (y/x) (area x y u v) R γ (c t)=0 := by
    rw [clock,m.fixed,mul_zero]
  obtain ⟨W,l,f,r,b⟩ := IsoAlgebra.free m.pos (clock_law m.law)
    (clock_step m j) h (physical m j)
  have g (t) (a : F t=0) : W t=0 := f t (by rw [clock,a,mul_zero])
  refine ⟨W,l,g,r,?_,b⟩
  have d:=congrArg W m.shape
  rw [l.sub,powerD l,r,l.one,prodD l,g _ m.gm,powerD l] at d
  apply mul_left_cancel₀ (mul_ne_zero m.ng (mul_ne_zero (by norm_num : (2:E)≠0) (nonzero m j)))
  norm_num only [Nat.cast_ofNat,pow_one] at d
  linear_combination -d

end
end Three.IsoRatio
