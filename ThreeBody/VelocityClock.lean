module

public import ThreeBody.KeplerTimes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A clock from size and radial momentum at negative energy

Its initial reading is a lower bound for every admissible total fall.
With a purely radial equilateral start and direct motion it is exact.
-/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman.Arc

variable (C : Arc) {d i : ℝ}

/-- Time left, evaluated with moment of inertia i and inward dilation d. -/
def reading (i d : ℝ) :=
  C.a/C.l*(π-2*arctan ((d/√i)/C.l)) - d/C.l^2

/-- Physical time plus the current reading. -/
def estimate (e : ℝ) (I W : ℝ → ℝ) (t : ℝ) :=
  t + C.reading (I t) (-(W t+e*t))

def change (r w L : ℝ) :=
  1 + L/C.l^2 + 2*C.a*(L-w^2)/(r*(C.l^2+w^2))

lemma rest : C.reading i 0 = C.period/2 := by
  rw [half_period,elapsed_pi]
  simp [reading]

lemma expanding (hd : d < 0) : C.period/2 < C.reading i d := by
  have hw := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hd.le
    (sqrt_nonneg i)) C.speed.le
  have ha : arctan (d/√i/C.l) ≤ 0 := by
    simpa using Real.arctan_strictMono.monotone hw
  have hl := C.speed
  have hh := C.axis
  rw [half_period,elapsed_pi,reading]
  linarith only [div_neg_of_neg_of_pos hd (sq_pos_of_pos hl),
    mul_nonpos_of_nonneg_of_nonpos (div_pos hh hl).le ha]

lemma change_mul {r w L : ℝ} (hr : 0 < r) :
      C.change r w L * (C.l^2*r*(C.l^2+w^2)) =
      (C.l^2+L)*r*(C.l^2+w^2) + 2*C.k*(L-w^2) := by
    have hc := C.speed
    have h₀ : 0 < C.l^2+w^2 := by positivity
    unfold change k
    field_simp

lemma change_nonneg {r w L : ℝ} (hr : 0 < r)
    (hh : w^2 ≤ 2*L+C.l^2) (hb : 2*C.k ≤ (2*L+2*C.l^2)*r) :
    0 ≤ C.change r w L ∧
    (C.change r w L = 0 → w^2 = 2*L+C.l^2 ∧ 2*C.k = (2*L+2*C.l^2)*r) := by
  have hc := C.speed
  have h₀ : 0 < C.l^2+w^2 := by positivity
  have hg : 0 < L+C.l^2 := by linarith only [hh,h₀]
  have h : 0 < C.l^2*r*(C.l^2+w^2) := by positivity
  have hm := C.change_mul (w := w) (L := L) hr
  by_cases hlt : L < w^2
  · have hz := mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr hlt.le)
    have hn := mul_nonneg (mul_pos hg hr).le (sub_nonneg.mpr hh)
    constructor
    · apply le_of_mul_le_mul_right _ h
      linarith only [hz,hn,hm]
    intro he
    have h₁ : 2*L+C.l^2-w^2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ (mul_pos hg hr)
      rw [he] at hm
      linarith only [hm,hz]
    have h₂ : (2*L+2*C.l^2)*r ≤ 2*C.k := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
      rw [he] at hm
      linarith only [hm,hn]
    exact ⟨le_antisymm hh (sub_nonpos.mp h₁),le_antisymm hb h₂⟩
  have ht : 0 < C.change r w L := by
    apply lt_of_mul_lt_mul_right _ h.le
    linarith only [hm,mul_pos (mul_pos hg hr) h₀,
      mul_nonneg C.k_pos.le (sub_nonneg.mpr (not_lt.mp hlt))]
  exact ⟨ht.le,fun h => (ht.ne' h).elim⟩

lemma change_zero {r w L : ℝ} (hr : 0 < r)
    (hh : w^2 = 2*L+C.l^2) (hb : 2*C.k = (2*L+2*C.l^2)*r) :
    C.change r w L = 0 := by
  have hl := C.speed
  have h₀ : 0 < C.l^2+w^2 := by positivity
  apply mul_right_cancel₀ (show (C.l^2*r*(C.l^2+w^2)) ≠ 0 by positivity)
  rw [C.change_mul hr,hb,hh]
  ring

end ThreeBody.Sundman.Arc
