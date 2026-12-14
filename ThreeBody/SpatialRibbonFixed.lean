module

public import ThreeBody.SpatialRibbonCalibration
public import ThreeBody.SpatialRibbonVariation

/-! # Varying the common velocity multiplier with fixed additive errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

/-- Move along the one-parameter family keeping the gravity constant,
masses, position and additive velocity error fixed. -/
structure Fixed (r : ℚ) (M : Masses) (Q W : Triple3) : Prop where
  constants : Family.Parameters (r:ℝ) M
  positions : Family.Box9 (r:ℝ) Q Seven.initial
  correction : Family.Box9 (r:ℝ) W 0

variable {W : Triple3} {a b : ℝ} {u v : Index → ℝ}

lemma Fixed.exact (hr : 0 ≤ r) : Fixed r Seven.masses Seven.initial 0 :=
  ⟨Family.Parameters.fixed (by exact_mod_cast hr),
    Family.Box9.refl (by exact_mod_cast hr) _,Family.Box9.refl (by exact_mod_cast hr) _⟩

lemma Fixed.start (h : Fixed r M Q W) (a : ℝ) :
    Inputs (r:ℝ) a M Q (W + Seven.velocities a) := by
  refine ⟨h.constants,h.positions,?_⟩
  intro i
  simpa using h.correction i

lemma Fixed.shared (h : Fixed r M Q W) (hm : 0 < m) (a b : ℝ) :
    Sec.Shared (units m) (seed m r) (a/2) (b/2) Q (W + Seven.velocities a)
      Q (W + Seven.velocities b) := by
  constructor
  · rw [initial hm]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.positions.norm
  · rw [speed,show 2*(a/2)=a by ring]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using (h.start a).velocity.norm
  · rw [initial hm,initial hm]
  rw [speed,speed,show 2*(a/2)=a by ring,show 2*(b/2)=b by ring,
    add_sub_cancel_right,add_sub_cancel_right]

/-- A row is the genuine time and distance data of a physical solution.
It must list every closest approach and give them in chronological order. -/
def Row (M : Masses) (Q W : Triple3) (l : ℝ) (u : Index → ℝ) :=
  ∃ D F τ, MaximalFlight M Q (W + Seven.velocities l) D F ∧
    Icc (0:ℝ) 12 ⊆ D ∧ Record F (l/2) τ ∧ u = measure F τ

theorem Fixed.realizes (h : Fixed r M Q W) (hm : 0 < m) (hr : r ≤ 1/65536)
    (ok : verify m r ws = true) (hl : |l| ≤ 2) :
    ∃ u, Row M Q W l u := by
  obtain ⟨D,F,H,hf,_⟩ := answer hm hr ok hl (h.start l)
  obtain ⟨τ,ht,_⟩ := hf.unique
  exact ⟨measure F τ,_,_,_,H,hf.domain,ht,rfl⟩

lemma Row.observed (h : Fixed r M Q W) (hl : |l| ≤ 2) (hu : Row M Q W l u) :
    Observed r l u := by
  obtain ⟨D,F,τ,H,ht,hf,rfl⟩ := hu
  exact ⟨hl,M,Q,_,_,_,_,h.start l,H,ht,hf,rfl⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
