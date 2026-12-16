module

public import ThreeBody.SpaceFlyoutCoulombImpactMixed

/-! # How unknown gravity affects the recovered masses -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
/-- The mass scaling that preserves these measured coefficients. -/
def compatible (g h r : ℝ) := 0 < r ∧ h^2*r^5=g^2

lemma changing (M N : Masses) : ∃ r, compatible M.G N.G r := by
  have hg := M.grav
  have hn := N.grav
  have hh : 0 < M.G^2/N.G^2 := by positivity
  refine ⟨(M.G^2/N.G^2)^((1:ℝ)/5),Real.rpow_pos_of_pos hh _,?_⟩
  rw [←Real.rpow_mul_natCast hh.le,show (1:ℝ)/5*(↑(5:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one,mul_div_cancel₀ _ (by positivity)]

lemma compatible.code_eq (hr : compatible h v r) (a b : ℝ) :
    code v (r*a) (r*b)=code h a b := by
  have hp := hr.1
  unfold code blend
  rw [←hr.2,←mul_add]
  by_cases hz : a+b=0
  · simp [hz]
  field_simp

lemma compatible.marker_eq (hr : compatible M.G N.G r)
    (hm : Ordered M a b c) (hn : Ordered N (r*a) (r*b) (r*c)) :
    √((M.G*M.total)^2*(a*(b+c)/M.total)^3) =
      √((N.G*N.total)^2*(r*a*(r*b+r*c)/N.total)^3) := by
  have ht : N.total=r*M.total := by rw [hm.total,hn.total]; ring
  have hp := hr.1
  have hg := M.total_pos
  congr 1
  rw [ht,mul_pow M.G,mul_pow N.G,←hr.2]
  field_simp

lemma TwoMass.scale (j : TwoMass h η β ω a b c) (hr : compatible h v r) :
    TwoMass v η β ω (r*a) (r*b) (r*c) := by
  refine ⟨mul_pos hr.1 j.pa,mul_pos hr.1 j.pb,mul_pos hr.1 j.pc,
    j.A.trans (hr.code_eq _ _).symm,j.B.trans (hr.code_eq _ _).symm,?_⟩
  rw [mul_div_mul_left _ _ hr.1.ne',mul_div_mul_left _ _ hr.1.ne']
  exact j.quotient

lemma Calibrated.scale (j : Calibrated h η β α a b c) (hr : compatible h v r) :
    Calibrated v η β α (r*a) (r*b) (r*c) :=
  ⟨mul_pos hr.1 j.pa,mul_pos hr.1 j.pb,mul_pos hr.1 j.pc,
    j.A.trans (hr.code_eq _ _).symm,j.B.trans (hr.code_eq _ _).symm,
    j.C.trans (hr.code_eq _ _).symm⟩

lemma compatible.one_of_same (hr : compatible M.G N.G r) (hg : M.G=N.G) : r=1 := by
  have he := hr.2
  rw [hg] at he
  apply (pow_left_inj₀ hr.1.le zero_le_one (by decide : (5:ℕ)≠0)).mp
  rw [one_pow]
  exact mul_left_cancel₀ (sq_pos_of_pos N.grav).ne' (by rw [he,mul_one])

end Impact

end Tidal.LongRange

end ThreeBody.Space
