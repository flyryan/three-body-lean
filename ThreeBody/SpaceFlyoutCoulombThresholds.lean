module

public import ThreeBody.SpaceFlyoutCoulombRecede

/-! # A strict gap between two-cluster and three-cluster coefficients -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
def marker (M : Masses) := (M.G*M.total)^2 * outerMass M ^ 3

lemma marker_pos (M : Masses) : 0 < marker M :=
  mul_pos (sq_pos_of_pos (mul_pos M.grav M.total_pos)) (pow_pos (outer_pos M) _)

lemma shape_sq (M : Masses) :
    kappa M ^ 2 = (M.G*M.total)^2*Sundman.weight M ^ 3 := by
  rw [kappa,mul_pow,Real.sq_sqrt (Sundman.weight_pos M).le]
  ring

lemma marker_lt (M : Masses) : marker M < kappa M ^ 2 := by
  have h : outerMass M < Sundman.weight M := by
    have hs := div_pos (mul_pos M.h₂ M.h₃) M.total_pos
    rw [outerMass,Sundman.weight,mul_add,add_div]
    linarith only [hs]
  rw [shape_sq,marker]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (outer_pos M).le (by decide))
    (sq_pos_of_pos (mul_pos M.grav M.total_pos))

lemma shape_cycle (M : Masses) : kappa (masses M) = kappa M := by
  have he : Sundman.weight (masses M) = Sundman.weight M := by
    simp only [Sundman.weight,Ejection.Cycle.total]
    unfold masses
    ring
  rw [kappa,he,Ejection.Cycle.total,kappa]
  rfl

lemma marker_cycle (M : Masses) : marker M = marker (masses M) ↔ M.m₁ = M.m₂ := by
  rw [marker,marker,Ejection.Cycle.total]
  change (M.G*M.total)^2 * _ = (M.G*M.total)^2 * _ ↔ _
  rw [mul_right_inj' (sq_pos_of_pos (mul_pos M.grav M.total_pos)).ne']
  constructor
  · intro h
    have he : outerMass M = outerMass (masses M) := by
      rcases lt_trichotomy (outerMass M) (outerMass (masses M)) with h₁|h₁|h₁
      · exact (h.not_lt (pow_lt_pow_left₀ h₁ (outer_pos M).le (by decide))).elim
      · exact h₁
      exact (h.symm.not_lt (pow_lt_pow_left₀ h₁ (outer_pos _).le (by decide))).elim
    rw [outerMass,outerMass,Ejection.Cycle.total,div_left_inj₀ M.total_pos.ne'] at he
    change M.m₁*(M.m₂+M.m₃) = M.m₂*(M.m₃+M.m₁) at he
    apply mul_right_cancel₀ M.h₃.ne'
    linarith only [he]
  intro he
  rw [outerMass,outerMass,Ejection.Cycle.total]
  unfold masses
  dsimp only
  rw [he,add_comm M.m₂ M.m₃]

lemma floor_limit (j : Forward M e D f) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    2*kappa M ≤ a := by
  by_contra! h
  have hn := not_tendsto_atTop_of_tendsto_nhds hf
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨t,⟨ho,hs⟩,he⟩ := ((j.ordinary_often hn (sub_pos.mpr hb')).and_eventually
    (hf.eventually_lt_const hb)).exists
  rw [Forward.potential] at hs
  linarith only [Forward.slope M ho,hs,he]

end Inertia

end Tidal.LongRange

end ThreeBody.Space
