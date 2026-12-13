module

public import ThreeBody.EscapeDriftCompare

/-! # Explicit polynomial threshold and comparison envelopes for the tail -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

namespace Drift

def linear (A : ℝ) := 8*A^2
def quadratic (A : ℝ) := 4*A*linear A
def cost (A : ℝ) := A*(linear A + quadratic A)
def threshold (A : ℝ) := max 1 (2*cost A)

structure Budget (A R δ : ℝ) : Prop where
  large : 1 ≤ A
  high : threshold A ≤ R
  delta : 0 < δ

def Fits (A δ : ℝ) (F h : ℝ → ℝ) (v y : ℝ → ℂ) (t : ℝ) : Prop :=
  √(F t) ≤ linear A*δ*(1+t) ∧ |h t| ≤ 2*A*δ ∧
  ‖v t‖ ≤ linear A*δ*(1+t) ∧ ‖y t‖ ≤ quadratic A*δ*(1+t)^2

def gap (A δ : ℝ) (F h : ℝ → ℝ) (v y : ℝ → ℂ) (t : ℝ) :=
  min (linear A*δ*(1+t) - √(F t)) (min (2*A*δ - |h t|)
    (min (linear A*δ*(1+t) - ‖v t‖) (quadratic A*δ*(1+t)^2 - ‖y t‖)))

lemma fits_iff : Fits A δ F h v y t ↔ 0 ≤ gap A δ F h v y t := by
  simp only [Fits,gap,le_min_iff,sub_nonneg]

lemma gap_continuous (H : Drift A R δ T F h j v y) (ht : t ∈ Icc 0 T) :
    ContinuousAt (gap A δ F h v y) t := by
  obtain ⟨_,_,_,_,_,dF,dh,_,dv,dy,_⟩ := H.rates t ht
  have hF := dF.continuousAt
  have hh := dh.continuousAt
  have hv := dv.continuousAt
  have hy := dy.continuousAt
  unfold gap
  fun_prop

namespace Budget
variable (D : Budget A R δ)
include D

lemma ap : 0 < A := zero_lt_one.trans_le D.large
lemma high_one : 1 ≤ R := (le_max_left _ _).trans D.high
lemma rp : 0 < R := zero_lt_one.trans_le D.high_one
lemma bp : 0 < linear A := by
  have := D.ap
  unfold linear
  positivity

lemma cp : 0 < quadratic A := by
  have := D.ap
  have := D.bp
  unfold quadratic
  positivity

lemma kp : 0 < cost A := mul_pos D.ap (add_pos D.bp D.cp)

lemma more : A < linear A := by
  unfold linear
  nlinarith only [D.large]

lemma more_y : A < quadratic A := by
  have h : 1 < linear A := D.large.trans_lt D.more
  unfold quadratic
  nlinarith only [mul_lt_mul_of_pos_left h D.ap,D.ap]

lemma amplitude : A*δ < linear A*δ := mul_lt_mul_of_pos_right D.more D.delta
lemma height : A*δ < quadratic A*δ := mul_lt_mul_of_pos_right D.more_y D.delta

lemma price (ht : 0 ≤ t) : cost A*δ/(R+t) ≤ δ/2 := by
  have hu : 2*cost A ≤ R := (le_max_right _ _).trans D.high
  have hr := D.rp
  rw [div_le_iff₀ (by positivity : 0 < R+t)]
  linarith only [mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right ht)) D.delta.le]

lemma total : cost A*δ/R ≤ δ/2 := by simpa only [add_zero] using D.price le_rfl

lemma price_sq (ht : 0 ≤ t) : cost A*δ/(R+t)^2 ≤ δ/2 := by
  have h : 1 ≤ R+t := D.high_one.trans (le_add_of_nonneg_right ht)
  have hr := D.rp
  exact (div_le_div_of_nonneg_left (mul_pos D.kp D.delta).le (by positivity)
    (by nlinarith only [h] : R+t ≤ (R+t)^2)).trans (D.price ht)

lemma init (H : Drift A R δ T F h j v y) : 0 ≤ gap A δ F h v y 0 := by
  rw [← fits_iff]
  simp only [Fits,add_zero,one_pow,mul_one]
  exact ⟨H.startF.trans D.amplitude.le,H.starth.trans (by linarith only [mul_pos D.ap D.delta]),
    H.startv.trans D.amplitude.le,H.starty.trans D.height.le⟩

end Budget
end Drift

end ThreeBody.Release.Escape
