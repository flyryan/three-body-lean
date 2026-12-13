module

public import ThreeBody.EscapeShapeTail

/-! # The sphere distinguishes oriented similarity classes of labeled triangles -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {x y u v c : ℂ}

lemma dot_mul (c x y : ℂ) : ⟪c*x,c*y⟫ = ‖c‖^2 * ⟪x,y⟫ := by
  simp only [complex_dot,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma cross_mul (c x y : ℂ) : cross (c*x) (c*y) = ‖c‖^2 * cross x y := by
  simp only [cross,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem shape_mul (hc : c ≠ 0) (x y : ℂ) : shape (c*x) (c*y) = shape x y := by
  have hn : ‖c‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
  have hd : sizeSq (c*x) (c*y) = ‖c‖^2 * sizeSq x y := by
    simp only [sizeSq,norm_mul]
    ring
  have h (a : ℝ) : ‖c‖^2*a / sizeSq (c*x) (c*y) = a / sizeSq x y := by
    rw [hd,mul_div_mul_left _ _ hn]
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  constructor
  · change (3*‖c*x‖^2-4*‖c*y‖^2)/sizeSq (c*x) (c*y) =
      (3*‖x‖^2-4*‖y‖^2)/sizeSq x y
    rw [← h,norm_mul,norm_mul]
    ring
  constructor
  · change (4*√3*⟪c*x,c*y⟫)/sizeSq (c*x) (c*y) = (4*√3*⟪x,y⟫)/sizeSq x y
    rw [← h,dot_mul]
    ring
  · change (4*√3*cross (c*x) (c*y))/sizeSq (c*x) (c*y) =
      (4*√3*cross x y)/sizeSq x y
    rw [← h,cross_mul]
    ring

lemma normalized_injective : Function.Injective (shape 1) := by
  intro y v h
  have hy : 0 < sizeSq 1 y := size_pos (.inl one_ne_zero)
  have hv : 0 < sizeSq 1 v := size_pos (.inl one_ne_zero)
  have hh := binary_chord hy
  rw [h,binary_chord hv,norm_one] at hh
  have hd : sizeSq 1 y = sizeSq 1 v := by
    field_simp at hh
    linarith only [hh]
  have h₁ := congrArg (fun p : Space3 => p 1) h
  have h₂ := congrArg (fun p : Space3 => p 2) h
  change 4*√3*⟪(1:ℂ),y⟫ / sizeSq 1 y = 4*√3*⟪(1:ℂ),v⟫ / sizeSq 1 v at h₁
  change 4*√3*cross 1 y / sizeSq 1 y = 4*√3*cross 1 v / sizeSq 1 v at h₂
  have hp : (4:ℝ) * √3 ≠ 0 := by positivity
  rw [hd,div_left_inj₀ hv.ne',mul_right_inj' hp] at h₁ h₂
  exact Complex.ext (by simpa [complex_dot] using h₁) (by simpa [cross] using h₂)

lemma normalize_shape (hx : x ≠ 0) (y : ℂ) : shape x y = shape 1 (y/x) := by
  have h := shape_mul (inv_ne_zero hx) x y
  rwa [inv_mul_cancel₀ hx,inv_mul_eq_div,eq_comm] at h

theorem shape_similarity (h : 0 < sizeSq x y) (g : 0 < sizeSq u v) :
    shape x y = shape u v ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c*x ∧ v = c*y := by
  constructor
  · intro hs
    have he : x = 0 ↔ u = 0 := by rw [← binary_iff h,← binary_iff g,hs]
    by_cases hx : x = 0
    · have hu := he.mp hx
      have hy : y ≠ 0 := by rintro rfl; simp [sizeSq,hx] at h
      have hv : v ≠ 0 := by rintro rfl; simp [sizeSq,hu] at g
      exact ⟨v/y,div_ne_zero hv hy,by rw [hx,hu,mul_zero],(div_mul_cancel₀ v hy).symm⟩
    · have hu := he.not.mp hx
      rw [normalize_shape hx,normalize_shape hu] at hs
      have hr := normalized_injective hs
      refine ⟨u/x,div_ne_zero hu hx,(div_mul_cancel₀ u hx).symm,?_⟩
      rw [show u/x*y = u*(y/x) by ring,hr,mul_div_cancel₀ _ hu]
  · rintro ⟨c,hc,rfl,rfl⟩
    exact (shape_mul hc x y).symm

/-- One direct similarity of the plane, with labels kept fixed. -/
def similar (P Q : Bodies ℂ) : Prop :=
  ∃ c b : ℂ, c ≠ 0 ∧ Q.1 = c*P.1+b ∧ Q.2.1 = c*P.2.1+b ∧ Q.2.2 = c*P.2.2+b

theorem body_shape_iff {P Q : Bodies ℂ} (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    bodyShape P = bodyShape Q ↔ similar P Q := by
  rw [bodyShape,bodyShape,shape_similarity (positive_size hp) (positive_size hq)]
  constructor
  · rintro ⟨c,hc,hx,hy⟩
    unfold leftGap at hx
    unfold outerGap at hy
    refine ⟨c,Q.1-c*P.1,hc,by ring,?_,?_⟩
    · linear_combination hx
    · linear_combination hy + hx/2
  · rintro ⟨c,b,hc,h₁,h₂,h₃⟩
    exact ⟨c,hc,by rw [leftGap,leftGap,h₁,h₂]; ring,
      by rw [outerGap,outerGap,h₁,h₂,h₃]; ring⟩

end ThreeBody.Release.Escape
