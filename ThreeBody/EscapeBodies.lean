module

public import ThreeBody.EscapeJacobi
public import ThreeBody.EscapeCircle
public import ThreeBody.DropFamilies
public import ThreeBody.TotalApproach

/-! # Physical equal-mass motions and their shape sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

def outerGap (Q : Bodies ℂ) := Q.2.2 - (Q.1 + Q.2.1)/2

def bodyShape (Q : Bodies ℂ) := shape (leftGap Q) (outerGap Q)

/-- A complete ordinary Newtonian motion in the center-of-mass frame.
The same labeled pair stays bounded throughout both ends of time. -/
structure Physical (M : Masses) (E ε : ℝ) (q w : ℝ → Bodies ℂ) : Prop where
  equal₂ : M.m₂ = M.m₁
  equal₃ : M.m₃ = M.m₁
  neg : E < 0
  ordinary : ∀ t, Sundman.ordinary (q t)
  dq : ∀ t, HasDerivAt q (w t) t
  dw : ∀ t, HasDerivAt w (M.accel (q t)) t
  center : ∀ t, M.center (q t) = 0
  drift : ∀ t, M.center (w t) = 0
  energy : ∀ t, M.energyOf (q t) (w t) = E
  angular : ∀ t r z, M.angular (q t) (w t) r z = 0
  noncollinear : triangle (q 0)
  unequal : scalene (q 0)
  unit : ∀ t, ‖bodyShape (q t)‖ = 1
  near : ∀ t, ∃ p ∈ circle, InnerProductGeometry.angle (bodyShape (q t)) p < ε
  bounded : ∃ L, ∀ t, ‖(q t).2.1 - (q t).1‖ ≤ L
  future₁ : Tendsto (fun t => ‖(q t).2.2 - (q t).1‖) atTop atTop
  future₂ : Tendsto (fun t => ‖(q t).2.2 - (q t).2.1‖) atTop atTop
  past₁ : Tendsto (fun t => ‖(q t).2.2 - (q t).1‖) atBot atTop
  past₂ : Tendsto (fun t => ‖(q t).2.2 - (q t).2.1‖) atBot atTop

lemma body_shape_circle {Q : Bodies ℂ} (h : Sundman.ordinary Q) :
    bodyShape Q ∈ circle ↔ ‖Q.2.2-Q.1‖ = ‖Q.2.2-Q.2.1‖ := by
  have hp : 0 < sizeSq (leftGap Q) (outerGap Q) :=
    size_pos (.inl (norm_pos_iff.mp h.1))
  rw [bodyShape,on_circle hp]
  rw [show outerGap Q + leftGap Q / 2 = Q.2.2 - Q.1 by unfold outerGap leftGap; ring,
    show outerGap Q - leftGap Q / 2 = Q.2.2 - Q.2.1 by unfold outerGap leftGap; ring]

lemma Physical.off_circle {q w : ℝ → Bodies ℂ} (H : Physical M E ε q w) :
    bodyShape (q 0) ∉ circle := by
  rw [body_shape_circle (H.ordinary 0)]
  intro he
  exact H.unequal.2.2 (congrArg (fun z : ℝ => z^2) he)

/-- Centered labeled positions (or velocities), scaled by the common factor a. -/
def assemble (a : ℝ) (x y : ℂ) : Bodies ℂ :=
  (a • ((-1/2:ℝ) • x - (1/3:ℝ) • y),
   a • ((1/2:ℝ) • x - (1/3:ℝ) • y),
   a • ((2/3:ℝ) • y))

lemma base_eq (a : ℝ) (x y : ℂ) :
    (assemble a x y).2.1 - (assemble a x y).1 = a • x := by
  unfold assemble
  module

lemma plus_eq (a : ℝ) (x y : ℂ) :
    (assemble a x y).2.2 - (assemble a x y).1 = a • (y + (1/2:ℝ) • x) := by
  unfold assemble
  module

lemma minus_eq (a : ℝ) (x y : ℂ) :
    (assemble a x y).2.2 - (assemble a x y).2.1 = a • (y - (1/2:ℝ) • x) := by
  unfold assemble
  module

lemma outer_eq (a : ℝ) (x y : ℂ) : outerGap (assemble a x y) = a • y := by
  have h (z : ℂ) : z / 2 = (1/2:ℝ) • z := by
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [outerGap,h]
  unfold assemble
  module

lemma centered (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (a : ℝ) (x y : ℂ) :
    M.center (assemble a x y) = 0 := by
  rw [Masses.center,h₂,h₃]
  unfold assemble
  module

end ThreeBody.Release.Escape
