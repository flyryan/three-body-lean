module

public import ThreeBody.SpaceFlyoutWaveSlope

/-! # Rates of the eight oscillator factors, including the vanishing spin -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Factor
variable (h : Dynamics W s l)
include h

lemma u : Slope l s (fun t => (W t).u) (W s).du := h.u
lemma v : Slope l s (fun t => (W t).v) (W s).dv := h.v

lemma a : Slope l s (fun t => (W t).A) (deltaA (W s)) :=
  (u h).add ((v h).scale Complex.I)
lemma d : Slope l s (fun t => (W t).B) (deltaB (W s)) :=
  (u h).sub ((v h).scale Complex.I)

lemma left (n : ℕ) : Slope l s (fun t => (W t).A^n)
    (n*Axis.rate (W s) .left*(W s).A^(n-1) + n*(-Complex.I)*(W s).A^n) := by
  apply Slope.wave
  exact (a h).change_rate (by rw [Axis.rate];ring)

lemma right (n : ℕ) : Slope l s (fun t => (W t).B^n)
    (n*Axis.rate (W s) .right*(W s).B^(n-1) + n*Complex.I*(W s).B^n) := by
  apply Slope.wave
  exact (d h).change_rate (by rw [Axis.rate];ring)

lemma barLeft (n : ℕ) : Slope l s (fun t => conj (W t).A^n)
    (n*Axis.rate (W s) .barLeft*conj (W s).A^(n-1) + n*Complex.I*conj (W s).A^n) := by
  apply Slope.wave
  exact (a h).bar.change_rate (by rw [Axis.rate,map_add,map_mul,Complex.conj_I];ring)

lemma barRight (n : ℕ) : Slope l s (fun t => conj (W t).B^n)
    (n*Axis.rate (W s) .barRight*conj (W s).B^(n-1) + n*(-Complex.I)*conj (W s).B^n) := by
  apply Slope.wave
  exact (d h).bar.change_rate (by rw [Axis.rate,map_sub,map_mul,Complex.conj_I];ring)

lemma speed (hs : 0 < (W s).S) (n : ℤ) : Slope l s (fun t => ((W t).S:ℂ)^n)
    (n*((W s).χ+Axis.rate (W s) .pace)*((W s).S:ℂ)^n) := by
  apply Slope.signed
  · rw [Slope,Axis.rate,←Complex.ofReal_add,←Complex.ofReal_mul,←rise_eq hs,
      ←Complex.ofReal_div]
    exact h.S.ofReal_comp
  exact_mod_cast hs.ne'

lemma spin (n : ℕ) : Slope l s (fun t => ((W t).K:ℂ)^n)
    (n*(-((W s).χ:ℂ))*((W s).K:ℂ)^n) := by
  apply Slope.power
  rw [Slope,←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_div]
  exact h.K.ofReal_comp

lemma distance (n : ℕ) : Slope l s (fun t => ((W t).Z:ℂ)^n)
    (n*(2*(W s).χ+Axis.rate (W s) .range)*((W s).Z:ℂ)^n) := by
  apply Slope.power
  rw [Slope,Axis.rate,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_mul,
    ←Complex.ofReal_add,←Complex.ofReal_mul,←shift_eq,←Complex.ofReal_div]
  exact h.Z.ofReal_comp

end Factor

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
