module

public import ThreeBody.SpaceFlyoutReading

/-! # Recovering the test from a lift, including a singular inner pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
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

lemma shift_separation (x : E) (P : Triple3) : separation (shiftBy x P) = separation P := by
  simp only [separation,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

lemma outsider (H : Run M e z) (ht : 0 < r₁ (z s)) (hu : 0 < r₃ (z s)) :
    HasDerivAt (fun t => (orbit M e z t).1) (vel M (z s)).1 (clock M e z s) := by
  rcases (r₂_nonneg (z s)).eq_or_lt with hm|hm
  · exact (H.spectator₂ hm.symm).1
  have ho : Sundman.ordinary (orbit M e z (clock M e z s)) := by
    rw [H.point,(H.valid s).ordinary,vol_pos]
    exact ⟨ht,hm,hu⟩
  have hv := (H.acts (show clock M e z s ∈ lifetime M e z from ⟨s,rfl⟩) ho).1.fst
  rw [(H.sync s).2] at hv
  exact hv

lemma jacobi_rate (H : Run M e z) (x y : E)
    (ht : 0 < r₁ (z s)) (hu : 0 < r₃ (z s)) :
    (M.m₂+M.m₃) • deriv (jacobi M (path M e z x y)) (clock M e z s) =
      M.total • (vel M (z s)).1 := by
  have hv : HasDerivAt (fun t => (path M e z x y t).1) ((vel M (z s)).1+y)
      (clock M e z s) :=
    (outsider H ht hu).add (line_deriv x y (clock M e z s)).fst
  have hc := H.free_center x y (show clock M e z s ∈ lifetime M e z from ⟨s,rfl⟩)
  have hh := (hv.sub hc).const_smul (M.total/(M.m₂+M.m₃))
  rw [add_sub_cancel_right] at hh
  unfold jacobi
  simp only [centered_offset]
  refine (congrArg (fun u : E => (M.m₂ + M.m₃) • u) hh.deriv).trans ?_
  rw [smul_smul,mul_div_cancel₀ _ (add_pos M.h₂ M.h₃).ne']

theorem clock_signal (H : Run M e z) (he : e < 0) (x y : E) (s : ℝ) :
    Report M e (z s) ↔
      Signal M (scale M e) (path M e z x y) (clock M e z s) := by
  have ht : clock M e z s ∈ lifetime M e z := ⟨s,rfl⟩
  rw [←test_signal he ((H.flight x y).laws _ ht)]
  change Report M e (z s) ↔ Test M e (shiftBy _ (orbit M e z (clock M e z s))) _
  rw [shift_test,H.point]
  constructor
  · rintro ⟨ha,hb,hp⟩
    rw [jacobi_rate H x y ha hb]
    exact hp
  intro hp
  have hs := (test_iff he _ _ _).mp hp
  have hi := (short_of_negative M he).pos.trans hs.1
  obtain ⟨h₁,_,h₃⟩ := gap_norms (H.valid s)
  rw [separation,h₁,h₃,lt_min_iff] at hi
  refine ⟨hi.1,hi.2,?_⟩
  rw [jacobi_rate H x y hi.1 hi.2] at hp
  exact hp

/-- A disk observation is sound and complete for the physical test
even when the chosen instant is exactly an internal collision. -/
theorem globe_signal (H : Run M e z) (he : e < 0) (x y : E) (s : ℝ) :
    Report M e (unpack (globe M e z s)) ↔
      Signal M (scale M e) (path M e z x y) (stamp (globe M e z s)) := by
  rw [globe_time,globe_eval,unpack_packed,clock_signal H he]

end Ejection
end Tidal

end ThreeBody.Space
