module

public import ThreeBody.SpaceFlyoutCoulombBalance

/-! # Weighted integration of a pair of oscillatory terms at arbitrary positive order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
variable {p p₁ : ℝ → E}

def seriesPair (M : Masses) (W : E) (n : ℕ) (Z Y : ℝ → E) (t : ℝ) :=
  ((epoch M W t)^n)⁻¹ • Z t + ((epoch M W t)^(n+1))⁻¹ • Y t

def seriesRate (n : ℕ) (u v : ℝ) (z x y b : E) :=
  ((u^n)⁻¹ • x + ((-(n:ℝ)/u^(n+1))*v) • z) +
    ((u^(n+1))⁻¹ • b + ((-((n+1:ℕ):ℝ)/u^(n+1+1))*v) • y)

lemma series_rate (n : ℕ) (ht : 0 < t) (hu : 0 < epoch M W t)
    (hz : HasDerivAt Z x t) (hy : HasDerivAt Y y t) :
    HasDerivAt (seriesPair M W n Z Y) (seriesRate n (epoch M W t)
      (1+shift M W/t) (Z t) x (Y t) y) t := by
  have he := epoch_rate M W ht
  exact (((inv_power hu n).comp t he).smul hz).add
    (((inv_power hu (n+1)).comp t he).smul hy)

lemma series_scale {u : ℝ} (hu : 0 < u) (n : ℕ) (v : ℝ) (z x y b : E) :
    u^(n+1) • seriesRate n u v z x y b =
      (u • x + (-(n:ℝ)*v) • z) + (b + (-((n+1:ℕ):ℝ)*v/u) • y) := by
  unfold seriesRate
  simp only [smul_add,smul_smul]
  rw [show u^(n+1)*(u^n)⁻¹ = u by rw [pow_succ']; field_simp,
    show u^(n+1)*(-((n:ℝ))/u^(n+1)*v)= -(n:ℝ)*v by field_simp,
    mul_inv_cancel₀ (pow_pos hu _).ne',one_smul,
    show u^(n+1)*(-((n+1:ℕ):ℝ)/u^(n+1+1)*v)= -((n+1:ℕ):ℝ)*v/u by
      rw [pow_succ u (n+1)]; field_simp]

lemma series_vanish (M : Masses) (W : E) (hn : 0 < n) (hz : Bdd Z) (hy : Bdd Y) :
    Tendsto (seriesPair M W n Z Y) atTop (𝓝 0) := by
  have hi (m : ℕ) (hm : m ≠ 0) : Tendsto (fun t => ((epoch M W t)^m)⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hm).comp (epoch_top M W))
  simpa only [add_zero] using! (vanish (hi n hn.ne') hz).add (vanish (hi (n+1) (by omega)) hy)

end Tidal.LongRange

end ThreeBody.Space
