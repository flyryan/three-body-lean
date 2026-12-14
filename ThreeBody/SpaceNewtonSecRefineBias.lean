module

public import ThreeBody.SpaceNewtonSecRefineMode

/-! # One simultaneous residual correction for all trusted channels. -/
@[expose] public section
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

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

open Recover

namespace Refine
variable {N b₀' : ℕ} {f₀ f' : Index → ℚ} {a₀ a₁ : Index → ℝ}
  {i₁ i₂ : Index} {p₁ q₁ : ℚ} {η₀ δ₀ : ℝ}
  {τ₀ d₀ : Fin 7 → ℝ} {s₀ : Finset Index}

/-- The recalibration multiplier is always in the validated interval,
including when the observations contain outliers. -/
def clip (p : ℚ) : ℚ := max (-2) (min 2 p)

def half (p : ℚ) : ℚ := clip p / 2

lemma half_ok (p : ℚ) : |(half p:ℝ)| ≤ 1 := by
  unfold half clip
  push_cast
  rw [abs_le]
  have hl := le_max_left (-2:ℝ) (min 2 (p:ℝ))
  have hu : max (-2:ℝ) (min 2 (p:ℝ)) ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> linarith

lemma half_dist (p : ℚ) (hx : |x| ≤ 1) (h : |(p:ℝ)-2*x| ≤ d) :
    |x-(half p:ℝ)| ≤ d/2 := by
  have hp := (abs_nonneg _).trans h
  rw [abs_le] at hx h ⊢
  unfold half clip
  push_cast
  rcases le_total (2:ℝ) p with h₀|h₀
  · rw [min_eq_left h₀,max_eq_right (by norm_num : (-2:ℝ) ≤ 2)]
    constructor <;> linarith
  rw [min_eq_right h₀]
  rcases le_total (-2:ℝ) p with h₁|h₁
  · rw [max_eq_right h₁]
    constructor <;> linarith
  rw [max_eq_left h₁]
  constructor <;> linarith

/-- The new forward model is evaluated at the clipped multiplier. Reuse
its residual at all trial points in this correction. -/
def adjust (p : ℚ) (f ref : Index → ℚ) (i : Index) :=
  f i - ref i + arithmetic (half p) (coefficients i)/Seven.base

lemma adjust_cast (p : ℚ) (f ref : Index → ℚ) (i : Index) :
    (adjust p f ref i:ℝ) = (f i:ℝ) - (ref i:ℝ) + centers (half p) i := by
  rw [adjust,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,arithmetic_cast,
    ←center_eval,mul_div_cancel_right₀ _ Seven.base_pos.ne']
  rfl

lemma adjust_ok (hx : |x| ≤ 1) (h : |(p₁:ℝ)-2*x| ≤ d)
    (he : Controls (1/10^14) x (half p₁) a₀ a₁)
    (hr : |(f₀ i₁:ℝ) - a₀ i₁| ≤ ρ)
    (ht : |(f' i₁:ℝ) - a₁ i₁| ≤ δ₀) :
    |(adjust p₁ f₀ f' i₁:ℝ)-centers x i₁| ≤
      ρ+δ₀+(1/10^14)*(d/2) := by
  have hv := he i₁
  push_cast at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left (half_dist p₁ hx h) (by norm_num))
  have hh := (abs_sub _ _).trans (add_le_add hr ht)
  rw [adjust_cast]
  convert (abs_add_le _ _).trans (add_le_add hh hu) using 1
  congr 1
  unfold centers
  ring

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
