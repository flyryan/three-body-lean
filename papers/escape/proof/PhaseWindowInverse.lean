import PhaseWindowPeak

/-! Express the two sign choices and the angular condition with reciprocal lengths. -/
namespace Three.PhaseWindow
noncomputable section
open PhasePrice PhaseSpectrum 
variable {a b c d J x y k h A R δ u v : ℝ}

def Fits (c d J h x y : ℝ) :=
  x≠0 ∧ y≠0 ∧ |y|≤|x| ∧ J*x^2≤h+c*x+d*y

def level (c d h x y : ℝ) := h+c*x+d*y-c*|x|-d*|y|

lemma inverse :
    Pay true c d J h A R ↔ Fits c d J h A⁻¹ R⁻¹ := by
  have k:J/rho true A R=J*(A⁻¹)^2:=by
    change J/A^2=_
    rw [div_eq_mul_inv,inv_pow]
  simp only [Pay,Fits,k,ne_eq,inv_eq_zero,abs_inv,div_eq_mul_inv]
  constructor
  · rintro ⟨a,r,p,_,j⟩
    exact ⟨a,r,(inv_le_inv₀ (abs_pos.mpr r) (abs_pos.mpr a)).mpr (sq_le_sq.mp p),j⟩
  rintro ⟨a,r,p,j⟩
  exact ⟨a,r,sq_le_sq.mpr ((inv_le_inv₀ (abs_pos.mpr r) (abs_pos.mpr a)).mp p),
    sq_pos_of_ne_zero a,j⟩

lemma evaluate (c d h A R : ℝ) : shift c d h A R=level c d h A⁻¹ R⁻¹ := by
  simp only [shift,level,abs_inv,div_eq_mul_inv]

theorem reciprocal :
    PhaseSpectrum.Attained true c d J h k ↔ ∃ x y : ℝ, Fits c d J h x y ∧ level c d h x y=k := by
  constructor
  · rintro ⟨A,R,p,z⟩
    exact ⟨A⁻¹,R⁻¹,inverse.mp p,(evaluate c d h A R).symm.trans z⟩
  rintro ⟨x,y,p,z⟩
  refine ⟨x⁻¹,y⁻¹,inverse.mpr ?_,?_⟩
  · simpa only [inv_inv] using p
  rwa [evaluate,inv_inv,inv_inv]

end
end Three.PhaseWindow
