module

public import ThreeBody.ReadingProjection
public import ThreeBody.ReadingPolynomial

/-! # One coefficient table for the 22-variable forward and 12-variable inverse tests -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

open Seven.Cube

def coefficients {n : ℕ} (a : Row) (i : Fin n) : ℝ := (entry a i 0:ℤ)

lemma weights_sum {n : ℕ} (a : Row) (ha : a.length=n) :
    (∑ i : Fin n, |coefficients a i|) = (mass a : ℝ) := by
  rw [mass_eq ha]
  simp only [coefficients,Int.cast_sum,Int.cast_abs]

abbrev Terms := Fin 253 → Fin 22 × Fin 22

def Fits (b : Source) (p : Terms) (x : Fin 22 → ℝ) (y : ℝ) : Prop :=
  |(2:ℝ)^224*y - b.constant - (∑ i : Fin 22, coefficients b.linear i*x i) -
    (∑ i : Fin 253, coefficients b.quad i*(x (p i).1*x (p i).2))| ≤ b.remainder

lemma fits_summary {b : Source} {s : Summary} (h : DataOf b s)
    {p : Terms} {x : Fin 22 → ℝ} {y : ℝ} (hx : ∀ i, |x i| ≤ 1/65536)
    (hy : Fits b p x y) : Matches s y := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  refine of_coefficients s x (coefficients b.linear) (coefficients b.quad) p y hx ?_ ?_ ?_
  · rw [weights_sum _ ha,hd]
  · rw [weights_sum _ hb,he]
  · rw [hc,hf]
    exact hy

/-- Conditional on the full polynomial error estimates. This does not
assume any coefficient sums, time ordering or closest-pass comparison. -/
theorem forward {t d : Fin 7 → ℝ} {x : Fin 22 → ℝ} {p : Terms}
    (hx : ∀ i, |x i| ≤ 1/65536)
    (h : ∀ k, Fits (timeRow k) p x (t k) ∧ Fits (distanceRow k) p x (d k)) :
    (∀ i, t i ∈ Set.Ioo 0 12 ∧ d i ∈ Set.Ioo 0 (3/5)) ∧
    (∀ i j, i < j → 3/4 < t j-t i) ∧ (∀ i, i ≠ 4 → d 4 < d i) :=
  Seven.Cube.table fun k =>
    ⟨fits_summary (summaries k).1 hx (h k).1, fits_summary (summaries k).2 hx (h k).2⟩

/-- The two radii use the very same table as the forward comparison. -/
theorem inverse_from_source (p : Assignment) (c : Report) :
    AllSelections (response (reduce original) p c) (1/2^25) 71000 ∧
    AllSelections (response (reduce original) p c) (1/2^24) 200000 := by
  rw [reduced]
  exact Stored.table p c

end ThreeBody.Recovery.Stored
