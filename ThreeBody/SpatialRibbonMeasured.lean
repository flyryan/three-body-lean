module

public import ThreeBody.SpatialRibbonFixed

/-! # Event records defined using only physical positions and times -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {W : Triple3} {a b : ℝ} {u v : Index → ℝ}

/-- Definition purely in terms of the physical flight. Sort the seven
times of closest approach and read the time and distance in each slot.
There is no polynomial fit or error assumption in this definition. -/
def Measurements (M : Masses) (Q W : Triple3) (l : ℝ) (u : Index → ℝ) : Prop :=
  ∃ D F, ∃ τ : Fin 7 → ℝ, MaximalFlight M Q (W + Seven.velocities l) D F ∧
    Icc (0:ℝ) 12 ⊆ D ∧ StrictMono τ ∧
    range τ = {t | ∃ i, t ∈ Icc (0:ℝ) 12 ∧ Visit F i t} ∧
    (∀ j, Visit F (Nominal.proposed j).label (τ j)) ∧ u = measure F τ

lemma Row.data (h : Row M Q W l u) : Measurements M Q W l u := by
  obtain ⟨D,F,τ,H,ht,hf,rfl⟩ := h
  exact ⟨_,_,_,H,ht,hf.ordered,hf.range_eq,fun j => (hf.at_time _ j).mpr rfl,rfl⟩

theorem Measurements.record (hu : Measurements M Q W l u) (h : Fixed r M Q W)
    (hm : 0 < m) (hr : r ≤ 1/65536) (ok : check m r ws = true)
    (hl : |l| ≤ 2) : Row M Q W l u := by
  obtain ⟨D,F,τ,H,ht,ho,hf,_,rfl⟩ := hu
  have hp := uniform (x := l/2) hm hr ok (half_unit hl)
    (by rw [show 2*(l/2)=l by ring]; exact h.start l) H
  obtain ⟨σ,hs,_⟩ := hp.unique
  have hg := ho.eq_of_range_eq hs.ordered (hf.trans hs.range_eq.symm)
  exact ⟨_,_,_,H,ht,hs,by rw [hg]⟩

theorem Fixed.measured (h : Fixed r M Q W) (hm : 0 < m) (hr : r ≤ 1/65536)
    (ok : verify m r ws = true) (hl : |l| ≤ 2) :
    ∃ u, Measurements M Q W l u := by
  obtain ⟨u,hu⟩ := h.realizes hm hr ok hl
  exact ⟨_,hu.data⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
