module

public import ThreeBody.SpaceNewtonSecMixed

/-! # Arithmetic of bounds for two function values and their difference. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

/-- Joint control on two evaluations at distance θ in the parameter. -/
structure Bound {V : Type} [NormedAddCommGroup V] (θ K B : ℝ) (u v : V) : Prop where
  left : ‖u‖ ≤ K
  right : ‖v‖ ≤ K
  rise : ‖u-v‖ ≤ B*θ

variable {V : Type} [NormedAddCommGroup V] {θ K K₁ K₂ D₁ D₂ d₀ : ℝ}
  {u₁ v₁ u₂ v₂ : V}

lemma scal (hx : |x| ≤ K) (hy : |y| ≤ K) (hd : |x-y| ≤ d*θ) :
    Bound θ K d x y := ⟨hx,hy,hd⟩

namespace Bound

lemma pos (h : Bound θ K d u₁ v₁) : 0 ≤ K := (norm_nonneg _).trans h.left

lemma weaken (h : Bound θ K d u₁ v₁) (ht : 0 ≤ θ) (hk : K ≤ K₁) (hd : d ≤ D₁) :
    Bound θ K₁ D₁ u₁ v₁ :=
  ⟨h.left.trans hk,h.right.trans hk,h.rise.trans (mul_le_mul_of_nonneg_right hd ht)⟩

lemma add (h : Bound θ K₁ D₁ u₁ v₁) (g : Bound θ K₂ D₂ u₂ v₂) :
    Bound θ (K₁+K₂) (D₁+D₂) (u₁+u₂) (v₁+v₂) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left g.left),
    (norm_add_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.rise g.rise)

lemma sub (h : Bound θ K₁ D₁ u₁ v₁) (g : Bound θ K₂ D₂ u₂ v₂) :
    Bound θ (K₁+K₂) (D₁+D₂) (u₁-u₂) (v₁-v₂) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add h.left g.left),
    (norm_sub_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h.rise g.rise)

lemma length (h : Bound θ K d u₁ v₁) : Bound θ K d ‖u₁‖ ‖v₁‖ := by
  exact ⟨by simpa using h.left,by simpa using h.right,(abs_norm_sub_norm_le _ _).trans h.rise⟩

lemma smul [NormedSpace ℝ V] (h : Bound θ K₁ D₁ x y) (g : Bound θ K₂ D₂ u₁ v₁) :
    Bound θ (K₁*K₂) (D₁*K₂+K₁*D₂) (x • u₁) (y • v₁) := by
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul]; exact mul_le_mul h.left g.left (norm_nonneg _) h.pos
  · rw [norm_smul]; exact mul_le_mul h.right g.right (norm_nonneg _) h.pos
  rw [show x • u₁ - y • v₁ = (x-y) • u₁ + y • (u₁-v₁) by
    rw [sub_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,add_mul,mul_right_comm D₁, mul_assoc K₁]
  exact add_le_add (mul_le_mul h.rise g.left (norm_nonneg _) ((norm_nonneg _).trans h.rise))
    (mul_le_mul h.right g.rise (norm_nonneg _) h.pos)

lemma mul (h : Bound θ K₁ D₁ x y) (g : Bound θ K₂ D₂ s t) :
    Bound θ (K₁*K₂) (D₁*K₂+K₁*D₂) (x*s) (y*t) := h.smul g

lemma div (h : Bound θ K₁ D₁ x y) (g : Bound θ K₂ D₂ s t)
    (hd : 0 < d₀) (hs : d₀ ≤ s) (ht : d₀ ≤ t) :
    Bound θ (K₁/d₀) ((D₁+D₂*(K₁/d₀))/d₀) (x/s) (y/t) := by
  have hs' := hd.trans_le hs
  have ht' := hd.trans_le ht
  have hu : |x/s| ≤ K₁/d₀ := by
    rw [abs_div,abs_of_pos hs']
    exact div_le_div₀ h.pos h.left hd hs
  have hv : |y/t| ≤ K₁/d₀ := by
    rw [abs_div,abs_of_pos ht']
    exact div_le_div₀ h.pos h.right hd ht
  refine scal hu hv ?_
  rw [show x/s-y/t = (x-y-(s-t)*(y/t))/s by field_simp; ring,abs_div,abs_of_pos hs',
    div_mul_eq_mul_div,add_mul,mul_right_comm D₂]
  apply div_le_div₀ _ _ hd hs
  · exact add_nonneg ((norm_nonneg _).trans h.rise)
      (mul_nonneg ((norm_nonneg _).trans g.rise) (div_nonneg h.pos hd.le))
  refine (abs_sub _ _).trans (add_le_add h.rise ?_)
  rw [abs_mul]
  exact mul_le_mul g.rise hv (abs_nonneg _) ((norm_nonneg _).trans g.rise)

lemma innerProd (h : Bound θ K₁ D₁ u v) {w₁ w₂ : E} (g : Bound θ K₂ D₂ w₁ w₂) :
    Bound θ (K₁*K₂) (D₁*K₂+K₁*D₂) ⟪u,w₁⟫ ⟪v,w₂⟫ := by
  refine scal ((abs_real_inner_le_norm u w₁).trans (mul_le_mul h.left g.left (norm_nonneg _) h.pos))
    ((abs_real_inner_le_norm v w₂).trans (mul_le_mul h.right g.right (norm_nonneg _) h.pos)) ?_
  rw [show ⟪u,w₁⟫ - ⟪v,w₂⟫ = ⟪u-v,w₁⟫ + ⟪v,w₁-w₂⟫ by
        rw [inner_sub_left,inner_sub_right]; ring,
    add_mul,mul_right_comm D₁,mul_assoc K₁]
  exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul h.rise g.left (norm_nonneg _) ((norm_nonneg _).trans h.rise)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul h.right g.rise (norm_nonneg _) h.pos)))

lemma eqs (h : Bound θ K d u₁ v₁) (hu : u₂ = u₁) (hv : v₂ = v₁) :
    Bound θ K d u₂ v₂ := hu.symm ▸ hv.symm ▸ h

end Bound

end Ribbon.Sec

end Newton

end ThreeBody.Space
