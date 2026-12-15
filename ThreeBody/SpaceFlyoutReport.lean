module

public import ThreeBody.SpaceFlyoutFiveInput

/-! # Testing every sphere observation including exact BC contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable {z : ℝ → Phase}

/-- The observer is defined with no internal velocity input. Only
the two exterior radii are used to recover the centered velocity. -/
def Report (M : Masses) (e : ℝ) (p : Phase) :=
  0 < r₁ p ∧ 0 < r₃ p ∧ Test M e (pos M p) (M.total • (vel M p).1)

lemma shift_test (M : Masses) (e : ℝ) (P : Triple3) (x w : E) :
    Test M e (shiftBy x P) w ↔ Test M e P w := by
  simp only [Test,Detection.observer,pair,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub]

theorem clock_signal (H : Run M e z) (x y : E) (s : ℝ) :
    Report M e (z s) ↔
      Signal M e (path M e z x y) (clock M e z s) := by
  rw [←test_signal]
  change Report M e (z s) ↔ Test M e (shiftBy _ (orbit M e z (clock M e z s))) _
  rw [shift_test,H.point]
  constructor
  · rintro ⟨ha,hb,hp⟩
    rw [Ejection.jacobi_rate H x y ha hb]
    exact hp
  intro hp
  have hs := ((test_iff _ _ _ _).mp hp).size
  have hi : 0 < separation (pos M (z s)) := by
    have hn : 0 ≤ innerRadius (pos M (z s)) := norm_nonneg _
    have hh := below (P:=pos M (z s)) M le_rfl
    linarith only [hh,hs,hn]
  obtain ⟨h₁,_,h₃⟩ := gap_norms (H.valid s)
  rw [separation,h₁,h₃,lt_min_iff] at hi
  refine ⟨hi.1,hi.2,?_⟩
  rw [Ejection.jacobi_rate H x y hi.1 hi.2] at hp
  exact hp

/-- A disk observation is sound and complete for the physical test
even when the chosen instant is exactly an internal collision. -/
theorem globe_signal (H : Run M e z) (x y : E) (s : ℝ) :
    Report M e (unpack (globe M e z s)) ↔
      Signal M e (path M e z x y) (stamp (globe M e z s)) := by
  rw [globe_time,globe_eval,unpack_packed,clock_signal H]

end BoundedPair
end Tidal

end ThreeBody.Space
