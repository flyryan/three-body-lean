module

public import ThreeBody.SpaceNewtonFill

/-! # Validated signed intervals in ordinary physical time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {p v₀ a : ℝ → Triple3} {J : ℝ}

/-- p,v₀,a are the position polynomial and its first two derivatives
with respect to x on [0,1]. The physical time is t+h*x. -/
structure Section (M : Masses) (F : ℝ → Triple3) (t h d ρ σ J : ℝ)
    (p v₀ a : ℝ → Triple3) : Prop where
  step : h ≠ 0
  positive : 0 < d
  nonneg : 0 ≤ ρ
  speed : 0 ≤ σ
  cost : 0 ≤ J
  first : ∀ x, HasDerivAt p (v₀ x) x
  second : ∀ x, HasDerivAt v₀ (a x) x
  margin : ∀ x ∈ Icc (0:ℝ) 1, Apart (p x) (d+2*ρ)
  defect : ∀ x ∈ Icc (0:ℝ) 1, ‖h^2 • M.accel (p x) - a x‖ + h^2 * rate M d * ρ ≤ J
  q₀ : ‖F t - p 0‖ + |h| * σ < ρ
  v₁ : ‖h • deriv F t - v₀ 0‖ + J ≤ |h| * σ

def positionError (F p : ℝ → Triple3) (t h x : ℝ) := F (t+h*x) - p x

def velocityError (F v₀ : ℝ → Triple3) (t h x : ℝ) := h • deriv F (t+h*x) - v₀ x

def forceError (M : Masses) (F a : ℝ → Triple3) (t h x : ℝ) := h^2 • M.accel (F (t+h*x)) - a x

lemma aff_deriv (t h x : ℝ) : HasDerivAt (fun u : ℝ => t+h*u) h x := by
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul h).const_add t)

variable (S : Section M F t h d ρ σ J p v₀ a)
include S

lemma Section.apart (hx : x ∈ Icc (0:ℝ) 1) (he : ‖positionError F p t h x‖ ≤ ρ) :
    Apart (F (t+h*x)) d := (S.margin x hx).move he

lemma Section.change (H : Dynamics M F) (hx : x ∈ Icc (0:ℝ) 1)
    (he : ‖positionError F p t h x‖ ≤ ρ) :
    HasDerivAt (positionError F p t h) (velocityError F v₀ t h x) x ∧
    HasDerivAt (velocityError F v₀ t h) (forceError M F a t h x) x := by
  obtain ⟨hq,hv⟩ := H.laws _ ((S.apart hx he).ordinary S.positive)
  refine ⟨(hq.scomp x (aff_deriv t h x)).sub (S.first x),?_⟩
  have ha := ((hv.scomp x (aff_deriv t h x)).const_smul h).sub (S.second x)
  rw [smul_smul,←sq] at ha
  exact ha

lemma Section.force (hx : x ∈ Icc (0:ℝ) 1) (he : ‖positionError F p t h x‖ ≤ ρ) :
    ‖forceError M F a t h x‖ ≤ J := by
  have hf := accel_lip M S.positive (S.apart hx he)
    ((S.margin x hx).weaken (le_add_of_nonneg_right (by have := S.nonneg; positivity))) he
  unfold forceError
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h^2 • M.accel (p x)) _).trans ?_
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),add_comm]
  apply le_trans _ (S.defect x hx)
  rw [mul_assoc (h^2) (rate M d)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (sq_nonneg _))

end Newton

end ThreeBody.Space
