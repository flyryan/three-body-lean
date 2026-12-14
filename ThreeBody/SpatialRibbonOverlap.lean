module

public import ThreeBody.SpatialRibbonRecovery

/-! # When the same physical launch fits two different multipliers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

lemma compare_velocity {e a b : ℝ} :
    Family.Box9 e (Seven.velocities a) (Seven.velocities b) ↔ |a-b| ≤ 500*e := by
  constructor
  · intro h
    have hz := (h 2).2.1
    norm_num [Seven.velocities,Seven.vector] at hz
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  intro hh
  have he : 0 ≤ e := by linarith [abs_nonneg (a-b)]
  rw [abs_le] at hh
  intro i
  fin_cases i <;> norm_num [Seven.velocities,Seven.vector,abs_le] <;>
    repeat' first | constructor | linarith

lemma shifted {e a b : ℝ} (hh : |a-b| ≤ 500*e) :
    Inputs e b Seven.masses Seven.initial (Seven.velocities a) := by
  have he : 0 ≤ e := by linarith [abs_nonneg (a-b)]
  exact ⟨Family.Parameters.fixed he,Family.Box9.refl he _,compare_velocity.mpr hh⟩

/-- Exactly when can two different nominal speed multipliers have
identical physical input? Even a perfect observation cannot separate them. -/
theorem overlap {e a b : ℝ} :
    (∃ M Q V, Inputs e a M Q V ∧ Inputs e b M Q V) ↔ |a-b| ≤ 1000*e := by
  constructor
  · rintro ⟨M,Q,V,ha,hb⟩
    have hp := (ha.velocity 2).2.1
    have hq := (hb.velocity 2).2.1
    norm_num [Seven.velocities,Seven.vector] at hp hq
    rw [abs_le] at hp hq ⊢
    constructor <;> linarith
  intro h
  rw [abs_le] at h
  refine ⟨_,_,Seven.velocities ((a+b)/2),shifted ?_,shifted ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

end ThreeBody.Space.Newton.Ribbon.SevenRun
