module

public import ThreeBody.SpaceFlyoutWaveEquations

/-! # Uniform domain for the normalized equations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
def decay (p s : ℝ) := 500/(500+24/100*p*s)

lemma decay_pos (hp : 1 ≤ p) (hs : 0 ≤ s) : 0 < decay p s := by
  unfold decay;positivity

lemma decay_le (hp : 1 ≤ p) (hs : 0 ≤ s) : decay p s ≤ 1 := by
  rw [decay,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ p by linarith) hs]

/-- Uniform pointwise bounds. Here b is the decay factor, not the signed pair spin. -/
structure Region (w : State) (p b : ℝ) : Prop where
  speed : 1 ≤ p
  b_pos : 0 < b
  b_le : b ≤ 1
  unit : ‖w.u‖^2+‖w.v‖^2 = 1
  A_le : ‖w.A‖ ≤ 100001/100000
  B_le : ‖w.B‖ ≤ 100001/100000
  k_le : |w.K| ≤ 1/100000
  theta_le : |w.θ| ≤ 1/100000
  s_lo : 98/100*p ≤ w.S
  s_hi : w.S ≤ 102/100*p
  z_pos : 0 < w.Z
  z_le : w.Z ≤ (10001/5000000)*b

lemma split_squares (a : State) :
    ‖a.A‖^2 = ‖a.u‖^2+‖a.v‖^2-2*(conj a.u*a.v).im ∧
    ‖a.B‖^2 = ‖a.u‖^2+‖a.v‖^2+2*(conj a.u*a.v).im := by
  simp [State.A,State.B,Complex.sq_norm,Complex.normSq_apply]
  constructor <;> ring

lemma split_unit (a : State) (h : ‖a.u‖^2+‖a.v‖^2=1) :
    a.A * conj a.A + a.B * conj a.B = 2 := by
  have hu : ‖a.A‖^2+‖a.B‖^2 = 2 := by rw [(split_squares a).1,(split_squares a).2,h];ring
  rw [Complex.mul_conj',Complex.mul_conj']
  exact_mod_cast hu

lemma ell_bounds {l : ℝ} (hl : 0 < l) (hx : l^2*(h/2) = -1) (ha : |h+2| ≤ 1/200000) :
    99999/100000 ≤ l ∧ l ≤ 100001/100000 := by
  obtain ⟨hm,hp⟩ := abs_le.mp ha
  have h1 := mul_le_mul_of_nonneg_left hp (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left hm (sq_nonneg l)
  constructor
  · nlinarith only [h2,hx,hl]
  · nlinarith only [h1,hx,hl]

lemma pace_bounds {l c p : ℝ} (hp : 1 ≤ p)
    (hl : 99999/100000 ≤ l ∧ l ≤ 100001/100000)
    (hr : |c-p| ≤ 61/10000) :
    98/100*p ≤ l*c ∧ l*c ≤ 102/100*p := by
  obtain ⟨hm,hn⟩ := abs_le.mp hr
  constructor
  · nlinarith only [hp,hm,mul_le_mul_of_nonneg_right hl.1
      (show 0 ≤ c by linarith only [hp,hm])]
  · nlinarith only [hp,hn,mul_le_mul_of_nonneg_right hl.2
      (show 0 ≤ c by linarith only [hp,hm])]

end Tidal.Shooting.Wave

end ThreeBody.Space
