module

public import ThreeBody.SpaceFlyoutLinkSecant

/-! # Quantitative monotonicity on each speed and energy slice -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

def selects (p k : ℝ) := ∃ D f, Tilt.Chosen p k D f

lemma selected (hp : 1 ≤ p) (hk : |k| < 1/100) :
    selects p k ↔ target p k = 0 := by
  constructor
  · rintro ⟨_,_,g⟩
    exact (of_chosen g).hit_iff.mpr g.limit
  · intro h
    obtain ⟨_,g⟩ := actual hp hk.le
    exact ⟨_,_,g.run,hp,hk,g.hit_iff.mp h⟩

lemma selects.speed (g : selects p k) : 1 ≤ p := by
  obtain ⟨_,_,h⟩ := g
  exact h.fast

lemma selects.small (g : selects p k) : |k| < 1/100 := by
  obtain ⟨_,_,h⟩ := g
  exact h.small

lemma selects.target_eq (g : selects p k) : target p k = 0 :=
  (selected g.speed g.small).mp g

theorem ratio (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (hv : |p-q| ≤ 3* |k-l|) (h : l ≤ k) :
    159/160 * (k-l) ≤ target p k-target q l ∧
    target p k-target q l ≤ 161/160 * (k-l) := by
  have hu := distortion hp hq hk hl hv
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le] at hu
  constructor <;> linarith only [hu.1,hu.2]

theorem separates (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (hv : |p-q| ≤ 3* |k-l|) :
    159/160 * |k-l| ≤ |target p k-target q l| ∧
    |target p k-target q l| ≤ 161/160 * |k-l| := by
  have hu := distortion hp hq hk hl hv
  have hc := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hu)
  constructor <;> linarith only [hc.1,hc.2]

lemma matching_energy (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (he : mass.energyOf initial (Tilt.velocity p k) = mass.energyOf initial (Tilt.velocity q l)) :
    |p-q| ≤ 3/400* |k-l| := by
  have hs := square_gap hk hl le_rfl
  rw [Tilt.energy,Tilt.energy] at he
  have hr : p^2-q^2 = -(3/2)*(k^2/2-l^2/2) := by linarith only [he]
  have ht := congrArg abs hr
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ p+q by linarith only [hp,hq]),
      abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3/2)] at ht
  linarith only [ht,hs,mul_le_mul_of_nonneg_right
    (show 2 ≤ p+q by linarith only [hp,hq]) (abs_nonneg (p-q))]

lemma same_energy_slice (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100) (hl : |l| ≤ 1/100)
    (he : mass.energyOf initial (Tilt.velocity p k) = mass.energyOf initial (Tilt.velocity q l)) :
    |p-q| ≤ 3* |k-l| :=
  (matching_energy hp hq hk hl he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

end Slow

end Shooting
end Tidal

end ThreeBody.Space
