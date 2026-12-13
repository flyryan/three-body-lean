module

public import ThreeBody.SpatialSevenData
public import ThreeBody.SpatialFiniteAnswer

/-! # A position budget for the spatial launch used in the seven-encounter experiment -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

open Seven (masses initial velocities)

lemma prepared_radial (H : Ready M X V p) : radial p = M.relative X V := by
  rw [←H.valid.radial_eq H.regular,H.position,H.velocity]
  simp only [Masses.relative,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

lemma interval_floor (hi : Covers i initial) :
    let p := prepare masses initial (velocities 1) i
    let e := masses.energyOf initial (velocities 1)
    3 / (10:ℝ)^26 < floorI masses e 12 (1/125000) p ∧
      floorI masses e 12 (1/125000) p < 4 / (10:ℝ)^26 := by
  have h := hi.ready masses (velocities 1)
  have hI : inertia masses (prepare masses initial (velocities 1) i) = 60 := by
    rw [inertia,h.position,centered_spread,initial_inertia]
  dsimp only [floorI]
  rw [hI,prepared_radial h,initial_radial,initial_energy]
  norm_num [cutoff,min_def]

/-- Every member except the zero multiplier has a finite, input-driven position
budget. This statement neither assumes nor certifies an encounter count. -/
theorem seven_positions (r : ℝ) (hr : r ≠ 0) :
    ∃ f, MaximalFlight masses initial (velocities r) univ f ∧
      ∀ T ε : ℝ, 0 < ε → ∀ i : Choices, Covers i initial →
      Answers (flightBudget masses initial (velocities r) axis₁ axis₂ i T ε)
        masses initial (velocities r) i T ε f :=
  finite_answer ordinary_seven (initial_spin hr)

/-- The endpoint of the fixed twelve-unit experiment, with its actual initial
velocities and absolute position tolerance one millionth of a unit. -/
theorem twelve :
    let V := velocities 1
    let i := preferred initial
    let ε : ℝ := 1/1000000
    ∃ f, MaximalFlight masses initial V univ f ∧
      Answers (flightBudget masses initial V axis₁ axis₂ i 12 ε)
        masses initial V i 12 ε f := by
  obtain ⟨f,H,h⟩ := seven_positions 1 one_ne_zero
  exact ⟨f,H,h 12 _ (by norm_num) _ (preferred_covers ordinary_seven)⟩

end Horizon

end ThreeBody.Space
