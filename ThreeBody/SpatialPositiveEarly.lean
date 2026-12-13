module

public import ThreeBody.SpatialPositiveEstimate

/-! # A rational lower bound for the size throughout the requested interval -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Horizon Horizon.PositiveTime

def early (p : Parameters) (Q V : Triple 3) (T : ℚ) (n : ℕ) : Bool :=
  decide (p.energy Q V ≠ .lt ∧ directed T (p.relative Q V) < 0 ∧
    |T| < p.lowerTime Q V n)

def earlyFloor (p : Parameters) (Q V : Triple 3) (T : ℚ) (n : ℕ) :=
  let L := p.lowerTime Q V n
  p.size Q * ((L-|T|)/L)^2

theorem early_safe (h : Sundman.ordinary (embed Q)) (ht : p.early Q V T n = true) :
    Safe p.real (embed Q) (embed V) T (p.earlyFloor Q V T n) := by
  rw [early,decide_eq_true_eq] at ht
  obtain ⟨he,hr,hu⟩ := ht
  have hn : p.relative Q V ≠ 0 := by
    intro hh
    simp [directed,hh] at hr
  obtain ⟨ha,ha',hk⟩ := estimate_ok h he hn n
  have hd : (directed T (p.relative Q V):ℝ) < 0 := by exact_mod_cast hr
  have hs : |(T:ℝ)| < (p.lowerTime Q V n:ℝ) := by exact_mod_cast hu
  simp only [directed_cast,relative_cast] at hd
  simp only [earlyFloor,lowerTime,directed_abs hr,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_pow,Rat.cast_div,Rat.cast_abs,clockMin_cast,Rat.cast_neg,
    size_cast,directed_cast,relative_cast] at hs ⊢
  exact clock_safe h ha ha' hd hk hs

theorem early_reaches (h : Sundman.ordinary (embed Q))
    (ht : p.early Q V T n = true) {D : Set ℝ} {F : ℝ → Triple3}
    (H : MaximalFlight p.real (embed Q) (embed V) D F) :
    (T:ℝ) ∈ D := (early_safe h ht).reached h H

end ThreeBody.Exact.Parameters
