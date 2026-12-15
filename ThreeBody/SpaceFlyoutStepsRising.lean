module

public import ThreeBody.SpaceFlyoutStepsIncrement

/-! # Strict increase of every signed minimum, including collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable (F : Sweep p k)

def sample (p k : ℝ) (n : ℕ) := (atIndex n).depth p k

lemma comparison (ha : 0 < h) (hl : 1/10000/h ≤ a)
    (hu : |a| ≤ 16/h) (hc : |c| ≤ 12/h)
    (hd : |d-a| ≤ |d|/10000+|c|/1000000) :
    d ∈ Icc (1/12500/h) (17/h) := by
  rw [div_eq_mul_inv _ h] at hl hu hc
  rw [div_eq_mul_inv _ h,div_eq_mul_inv 17 h]
  have he := inv_pos.mpr ha
  have hm : 0 < d := by
    by_contra! hn
    rw [abs_of_nonpos hn] at hd
    linarith only [hn,(abs_le.mp hd).1,hc,hl,he]
  rw [abs_of_pos hm] at hd
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
    (abs_le.mp hu).2,hc,hl,he]

theorem increment (n : ℕ) :
    sample p k (n+1)-sample p k n ∈
      Icc (1/12500/(weight F n)^3) (17/(weight F n)^3) :=
  comparison (pow_pos (weight_pos F n) 3) (spin_step F n) (spin_cap F n) (heat_step F n)
    (((atIndex (n+1)).value F).discrepancy ((atIndex n).value F))

include F

theorem rising : StrictMono (sample p k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sub_pos.mp (lt_of_lt_of_le (by have := weight_pos F n; positivity)
    (increment F n).1)

theorem approach : Tendsto (sample p k) atTop (𝓝 (final.depth p k)) := by
  have h : Tendsto (fun n => |F.reading n-target p k| * 2 +
      |thermal F n-final.heat F|) atTop (𝓝 0) := by
    simpa using (((F.limit.sub_const (target p k)).abs.mul_const 2).add
      (((final_heat F).1.sub_const (final.heat F)).abs))
  rw [←tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm _ h
  intro n
  rw [Real.norm_eq_abs]
  have hh := ((atIndex n).value F).discrepancy (final.value F)
  rw [Pass.spin,Pass.spin,Pass.heat,Pass.heat,F.measure_eq] at hh
  have hz := abs_sub_abs_le_abs_sub (sample p k n-final.depth p k) (F.reading n-target p k)
  change |sample p k n-final.depth p k - (F.reading n-target p k)| ≤
    |sample p k n-final.depth p k|/10000+|thermal F n-final.heat F|/1000000 at hh
  linarith only [hz,hh,abs_nonneg (thermal F n-final.heat F),abs_nonneg (F.reading n-target p k)]

theorem below (n : ℕ) : sample p k n < final.depth p k :=
  (rising F (Nat.lt_succ_self n)).trans_le
    (ge_of_tendsto (approach F) (eventually_atTop.2 ⟨n+1,fun _ h => (rising F).monotone h⟩))

end Tidal.Shooting.Steps

end ThreeBody.Space
