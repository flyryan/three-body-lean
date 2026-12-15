module

public import ThreeBody.SpaceFlyoutShiftSpecification

/-! # A single polynomial certificate can be shared by every query in a batch -/
@[expose] public section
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
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical Enclosures
namespace Probe
variable {n N i : ℕ} {lo hi q : ℚ} {ia ib ix : Ball} {z₀ : Wave.Numerical.Request}
  {F : Wave.Numerical.Formula} {w₀ : Query}

open Depth.Demand

def prepare (w : Query) (n N : ℕ) : Option Wave.Numerical.Formula :=
  if w.valid && (0 < n) then proposal ⟨sweep (w.input n) n,N⟩ else none

def readSpin (F : Wave.Numerical.Formula) (w : Query) (n : ℕ) (lo hi : ℚ) :=
  report n (forward F (w.input n) n (pack n lo hi))

def readLaunch (F : Wave.Numerical.Formula) (w : Query) (n i : ℕ) (lo hi : ℚ) :=
  report n (inverse F (w.input n) n (pack n lo hi) i)

theorem ready (h : prepare w₀ n N = some F) :
    w₀.valid = true ∧ 0 < n ∧ proposal ⟨sweep (w₀.input n) n,N⟩ = some F := by
  unfold prepare at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  split at h
  next h₀ => exact ⟨h₀.1,h₀.2,h⟩
  contradiction

/-- Every launch in the input interval has a unique true final signed spin,
and the returned interval contains the spins of all those launches. -/
theorem spin (h : prepare w₀ n N = some F)
    (h₁ : -(1/100000) ≤ lo) (h₂ : hi ≤ 1/100000)
    (hl : (lo:ℝ) ≤ k) (hu : k ≤ (hi:ℝ)) :
    (∃! r, Produces w₀ k r) ∧ ∀ r, Produces w₀ k r → (readSpin F w₀ n lo hi).contains r := by
  obtain ⟨hw,hn,hv⟩ := ready h
  have hk : |k| ≤ 1/100000 := by
    rw [abs_le]
    exact ⟨(show -(1/100000:ℝ) ≤ (lo:ℝ) from by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁).trans hl,
      hu.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr h₂)⟩
  have hm := hk.trans (by norm_num : (1:ℝ)/100000 ≤ 1/100)
  have hp := (Depth.Demand.curve hw).fast k
  have ha := end_bounds (forward_ok hp hk hn (input_ok hw hm n) hv (pack_ok hl hu))
  simp only [produces_iff hw,Tune.Matches]
  exact ⟨⟨_,⟨hm,rfl⟩,fun _ hr => hr.2.symm⟩,fun _ hr => hr.2 ▸ ha⟩

/-- Inverse in the physical range |k| ≤ 1/100. No additional choices of a
launch velocity are hidden by the smaller computational interval. -/
theorem launch (h : prepare w₀ n N = some F)
    (h₁ : -(1/200000) ≤ lo) (h₂ : hi ≤ 1/200000)
    (hl : (lo:ℝ) ≤ r) (hu : r ≤ (hi:ℝ)) (i : ℕ) :
    (∃! k, Produces w₀ k r) ∧ ∀ k, Produces w₀ k r → (readLaunch F w₀ n i lo hi).contains k := by
  obtain ⟨hw,hn,hv⟩ := ready h
  have hr : |r| ≤ 1/200000 := by
    rw [abs_le]
    exact ⟨(show -(1/200000:ℝ) ≤ (lo:ℝ) from by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁).trans hl,
      hu.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr h₂)⟩
  refine ⟨exists_unique hw hr,?_⟩
  intro k ht
  have hk := solve_small hw hr ht
  have hp := (Depth.Demand.curve hw).fast k
  obtain ⟨hm,he⟩ := (produces_iff hw).mp ht
  apply end_bounds
  exact inverse_ok hp hk hn (input_ok hw hm n) hv (he.symm ▸ pack_ok hl hu) i

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
