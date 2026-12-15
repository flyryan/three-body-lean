module

public import ThreeBody.SpatialTuneInfimum

/-! # The late minimum is within 1.28 percent of one quarter of squared launch error -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

lemma Peri.upper (G : Peri h b r) : r ≤ 25001/100000 * b^2 := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) G.cap 2
  rw [sq_abs] at hb
  linarith only [G.correction.2,mul_le_mul_of_nonneg_right hb (sq_nonneg b),sq_nonneg b]

lemma Peri.of_error (G : Peri h b r) (hu : |b-u| ≤ |u|/128) :
    246/1000*u^2 ≤ r ∧ r ≤ 254/1000*u^2 := by
  have hi : 127/128*|u| ≤ |b| := by
    rw [abs_sub_comm] at hu
    linarith only [hu,abs_sub_abs_le_abs_sub u b]
  have hs : |b| ≤ 129/128*|u| := by linarith only [hu,abs_sub_abs_le_abs_sub b u]
  have ha := pow_le_pow_left₀ (by positivity) hi 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [mul_pow,sq_abs,sq_abs] at ha hb
  constructor <;> linarith only [ha,hb,G.range.1,G.upper,sq_nonneg u]

lemma Peri.of_final_error (G : Peri h b r) (hu : |b-u| ≤ |u|/160) :
    2468/10000*u^2 ≤ r ∧ r ≤ 2532/10000*u^2 := by
  have hi : 159/160*|u| ≤ |b| := by
    rw [abs_sub_comm] at hu
    linarith only [hu,abs_sub_abs_le_abs_sub u b]
  have hs : |b| ≤ 161/160*|u| := by linarith only [hu,abs_sub_abs_le_abs_sub b u]
  have ha := pow_le_pow_left₀ (by positivity) hi 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [mul_pow,sq_abs,sq_abs] at ha hb
  constructor <;> linarith only [ha,hb,G.range.1,G.upper,sq_nonneg u]

theorem Trial.detuning (H : Trial p k D f) (h : selects q l) (hu : |p-q| ≤ 3*|k-l|) :
    let d := liminf (lengthAt f) atTop
    (Average.minima f).NeBot ∧ Tendsto (lengthAt f) (Average.minima f) (𝓝 d) ∧
      2468/10000*(k-l)^2 ≤ d ∧ d ≤ 2532/10000*(k-l)^2 := by
  obtain ⟨α,hα⟩ := H.exists_ray
  let g : Sweep p k := ⟨D,f,α,H,hα⟩
  obtain ⟨ha,hb,_,_,G⟩ := g.minima_law
  have he := distortion H.fast h.speed H.small h.small.le hu
  rw [h.target_eq,sub_zero] at he
  exact ⟨ha,hb,G.of_final_error he⟩

end Tidal.Shooting.Slow

end ThreeBody.Space
