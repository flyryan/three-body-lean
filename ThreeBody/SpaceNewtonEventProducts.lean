module

public import ThreeBody.SpaceNewtonEventCurve

/-! # Error bounds for the squared-distance derivative and its slope -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

def capacity (R : ℕ) (u : Vec) : ℚ := (mass u:ℚ) / R

lemma capacity_ok (R : ℕ) (u : Vec) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖fitted R u x‖ ≤ (capacity R u:ℝ) := by
  rw [capacity,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    fitted,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (vec_bound u hx) (by positivity)

def Track.prodZ (b : Track) : Coeff := innerZ b.q b.v
def Track.curvatureZ (b : Track) : Coeff := plus (innerZ b.q b.a) (innerZ b.v b.v)

def Track.productError (b : Track) : ℚ :=
  b.dq * capacity b.scale b.v + b.dv * (capacity b.scale b.q + b.dq)
def Track.slopeError (b : Track) : ℚ :=
  b.dq * capacity b.scale b.a + b.dv * (capacity b.scale b.q + b.dq) +
  (b.dv * capacity b.scale b.v + b.dv * (capacity b.scale b.v + b.dv))

lemma scalar_defect {y₁ y₂ y₃ y₄ : E} (ha : ‖y₁-y₂‖ ≤ α) (hb : ‖y₃-y₄‖ ≤ β)
    (hu : ‖y₂‖ ≤ x) (hv : ‖y₄‖ ≤ y) :
    |⟪y₁,y₃⟫ - ⟪y₂,y₄⟫| ≤ α*y + β*(x+α) := by
  have he : ⟪y₁,y₃⟫ - ⟪y₂,y₄⟫ = ⟪y₁-y₂,y₄⟫ + ⟪y₃-y₄,y₁⟫ := by
    rw [inner_sub_left,real_inner_comm y₁ (y₃-y₄),inner_sub_right]
    ring
  have hu' := (norm_le_norm_sub_add y₁ y₂).trans (add_le_add ha hu)
  rw [add_comm α] at hu'
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ha hv (norm_nonneg _) ((norm_nonneg _).trans ha)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hb hu' (norm_nonneg _) ((norm_nonneg _).trans hb))))

lemma fitted_inner (R : ℕ) (q v : Vec) (x : ℝ) :
    ev (innerZ q v) x / (R:ℝ)^2 = ⟪fitted R q x,fitted R v x⟫ := by
  rw [fitted,fitted,real_inner_smul_left,real_inner_smul_right,innerZ_eq,div_eq_mul_inv,←inv_pow]
  ring

lemma Tracking.product (hC : Tracking b U V₀ A₀) (hx : x ∈ Icc (0:ℝ) 1) :
    |radialPair U V₀ x - ev b.prodZ x / (b.scale:ℝ)^2| ≤ (b.productError:ℝ) := by
  rw [Track.prodZ,fitted_inner,Track.productError]
  push_cast
  exact scalar_defect (hC.pos x hx) (hC.speed x hx) (capacity_ok _ _ hx) (capacity_ok _ _ hx)

lemma Tracking.slope (hC : Tracking b U V₀ A₀) (hx : x ∈ Icc (0:ℝ) 1) :
    |slopePair U V₀ A₀ x - ev b.curvatureZ x / (b.scale:ℝ)^2| ≤ (b.slopeError:ℝ) := by
  rw [Track.curvatureZ,plus_ev,add_div,fitted_inner,fitted_inner,slopePair,add_sub_add_comm,
    Track.slopeError]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add
    (scalar_defect (hC.pos x hx) (hC.accel x hx) (capacity_ok _ _ hx) (capacity_ok _ _ hx))
    (scalar_defect (hC.speed x hx) (hC.speed x hx) (capacity_ok _ _ hx) (capacity_ok _ _ hx)))

end Newton

end ThreeBody.Space
