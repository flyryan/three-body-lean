module

public import ThreeBody.SpaceNewtonDecodeTurn

/-! # The information-theoretic obstruction at seven adversarial replacements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

/-- An honest slot is only required to be within the sensor tolerance.
The remaining observations can take arbitrary values. -/
def Consistent (n : ℕ) (η : ℝ) (f : Index → ℚ) (u : Index → ℝ) : Prop :=
  ∃ s : Finset Index, n ≤ s.card ∧ ∀ i ∈ s, |(f i:ℝ)-u i| ≤ η

theorem six_errors (hx : |x| ≤ 1) (he : Seven.Within x τ d₀)
    (hh : Consistent 8 η f (reading τ d₀)) :
    |(decode f:ℝ) - 2*x| ≤ 7/10^19 + 75012000 * η := by
  obtain ⟨s,hs,hu⟩ := hh
  exact decode_ok hx he hs hu

/-- At any positive measuring tolerance two possible source rows can
become indistinguishable if seven of the fourteen slots can be wrong.
In particular the endpoints -2 and 2 force worst-case error at least 2. -/
theorem seven_errors (hη : 0 < η) (u v : Index → ℝ) :
    ∃ g : Index → ℚ, Consistent 7 η g u ∧ Consistent 7 η g v ∧
      ∀ decoder : (Index → ℚ) → ℝ, 2 ≤ |decoder g - (-2)| ∨ 2 ≤ |decoder g - 2| := by
  let w : Index → ℝ := fun i => if i.val < 7 then u i else v i
  choose g hg using fun i => exists_rat_near (w i) hη
  let a : Finset Index := Finset.univ.filter fun i => i.val < 7
  let b : Finset Index := Finset.univ.filter fun i => ¬i.val < 7
  have ha : 7 ≤ a.card := by unfold a; decide +kernel
  have hb : 7 ≤ b.card := by unfold b; decide +kernel
  refine ⟨g,⟨a,ha,?_⟩,⟨b,hb,?_⟩,?_⟩
  · intro i hi
    have h := (hg i).le
    rw [abs_sub_comm]
    rwa [show w i = u i by exact ite_eq_left (Finset.mem_filter.mp hi).2] at h
  · intro i hi
    have h := (hg i).le
    rw [abs_sub_comm]
    rwa [show w i = v i by exact ite_eq_right (Finset.mem_filter.mp hi).2] at h
  intro decoder
  rcases le_total 0 (decoder g) with h|h
  · left; linarith only [h,le_abs_self (decoder g - (-2))]
  right; linarith only [h,neg_le_abs (decoder g-2)]

end Ribbon.Recover

end Newton

end ThreeBody.Space
