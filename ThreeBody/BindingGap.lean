module

public import ThreeBody.ShapeMinimum

/-! # The exact deficit from the least binding energy -/
@[expose] public section
noncomputable section
open Real
namespace ThreeBody.Sundman

/-- The tangent error is quadratic in the difference of the lengths. -/
def defect (w x s : ℝ) := w*(x-s)^2*(x+2*s)/x

lemma defect_eq {x : ℝ} (hx : 0 < x) (w s : ℝ) :
    defect w x s = 2*s^3*(w/x) - (3*w*s^2-w*x^2) := by
  unfold defect
  field_simp
  ring

lemma defect_nonneg {w x s : ℝ} (hw : 0 < w) (hx : 0 < x) (hs : 0 < s) :
    0 ≤ defect w x s := by unfold defect; positivity

lemma defect_zero {w x s : ℝ} (hw : 0 < w) (hx : 0 < x) (hs : 0 < s)
    (h : defect w x s ≤ 0) : x = s := by
  by_contra hn
  have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  unfold defect at h
  exact h.not_gt (by positivity)

theorem weighted_gap {p b c x y z s : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (p+b+c)*s^2 = p*x^2+b*y^2+c*z^2) :
    defect p x s+defect b y s+defect c z s =
      2*s^2*((p/x+b/y+c/z)*s-(p+b+c)) := by
  rw [defect_eq hx,defect_eq hy,defect_eq hz]
  linarith only [h]

theorem weighted_rigid {p b c x y z : ℝ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : (p/x+b/y+c/z)*√(p*x^2+b*y^2+c*z^2) ≤ (p+b+c)*√(p+b+c)) :
    x = y ∧ y = z := by
  let w := p+b+c
  let i := p*x^2+b*y^2+c*z^2
  let s := √i/√w
  have hw : 0 < w := by unfold w; positivity
  have hi : 0 < i := by unfold i; positivity
  have hs : 0 < s := by unfold s; positivity
  have h : w*s^2 = i := by
    unfold s
    rw [div_pow,sq_sqrt hi.le,sq_sqrt hw.le]
    field_simp
  have hsum : defect p x s+defect b y s+defect c z s ≤ 0 := by
    rw [weighted_gap hx hy hz h]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr hw)]
    exact he
  have a := defect_nonneg hp hx hs
  have b' := defect_nonneg hb hy hs
  have d := defect_nonneg hc hz hs
  have ha := defect_zero hp hx hs (by linarith only [hsum,b',d])
  have h₁ := defect_zero hb hy hs (by linarith only [hsum,a,d])
  have h₂ := defect_zero hc hz hs (by linarith only [hsum,a,b'])
  exact ⟨ha.trans h₁.symm,h₁.trans h₂.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E}

theorem binding_rigid (h : ordinary Q) (he : M.binding Q * √(M.spread Q) ≤ kappa M) :
    Uniform.equilateral Q := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  rw [binding_eq,mul_assoc,kappa,mul_assoc (M.G*M.total)] at he
  have hh := le_of_mul_le_mul_left he (mul_pos M.grav M.total_pos)
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,weight] at hh
  obtain ⟨h₁,h₂⟩ := weighted_rigid (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
    (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
    ha hb hc hh
  exact ⟨congrArg (·^2) h₁,congrArg (·^2) h₂⟩

theorem binding_strict (M : Masses) (h : ordinary Q) (hn : ¬Uniform.equilateral Q) :
    kappa M < M.binding Q * √(M.spread Q) :=
  lt_of_not_ge fun he => hn (binding_rigid h he)

end ThreeBody.Sundman
