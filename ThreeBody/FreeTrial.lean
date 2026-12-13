module

public import ThreeBody.FreeAngle

/-! # A comparison against any fixed regular reference at negative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

/-- No endpoint data, sign of the initial rate, or monotonicity of size is required. -/
theorem free_trial (H : Fan D 0 1 T P) (ht : 0 < T)
    (h₀ : Dynamics D 0 1 P 0) (hr : 0 < P.detGram 0)
    {x y : E} (hx : D.Regular x y) {i h d : ℝ}
    (hb : ∀ t ∈ Ioo 0 T, h ≤ D.V (P.x t) (P.y t)) (ha : D.V x y = h)
    (hi : 0 < i) (hs : ‖x‖^2+‖y‖^2 = i) (hd : 0 < d) (hz : d^2 = i*h) :
    d/i*T ≤ π/2+arctan ((P.tensor 0).Q x y/d) := by
  rw [← neg_neg (arctan _),← arctan_neg,← neg_div,← sub_eq_add_neg]
  refine free_angle (f := fun s => -(P.tensor s).Q x y) ht hi hd hz ?_ ?_
  · apply ContinuousOn.neg
    intro t hu
    have hh : Dynamics D 0 1 P t ∧ 0 < P.detGram t := by
      rcases hu.1.eq_or_lt with hh|hh
      · subst t;exact ⟨h₀,hr⟩
      exact ⟨H.flow t ⟨hh,hu.2⟩,H.free t ⟨hh,hu.2⟩⟩
    exact (tensor_continuous hh.1 hh.2
      (continuousAt_const (y := x)) (continuousAt_const (y := y))).continuousWithinAt
  intro u hu
  have hw := ((H.jet hu).fixed x y).neg
  rw [Euler.matrix_zero] at hw
  refine ⟨_,hw,?_⟩
  have hv : h ≤ (D.force (P.x u) (P.y u)).Q x y := by
    have hh := D.defect_nonneg (regular_rank (H.free u hu)) hx
    unfold Euler.defect at hh
    linarith only [hb u hu,hh,ha]
  rw [neg_sq]
  linarith only [norm_control (P.tensor u) x y hi hs,mul_le_mul_of_nonneg_left hv hi.le]

end ThreeBody.Brake
