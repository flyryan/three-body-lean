module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownData

/-! # One common mass list and quantitative energy difference -/
@[expose] public section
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Known

open Lift
variable {x : Point 6} {R₀ : ℝ}

/-- The mass labels are distinct. The collision involves the two lighter
bodies. Their ratio is fixed exactly and the remaining ratio is bounded. -/
structure Ratios (M : Masses) : Prop where
  share : 59*M.m₂ = 41*M.m₃
  band : (59269/1000)*(M.m₂+M.m₃)<M.m₁ ∧ M.m₁<(59270/1000)*(M.m₂+M.m₃)

lemma Ratios.ordering (j : Ratios M) : M.m₂<M.m₃ ∧ M.m₃<M.m₁ := by
  constructor <;> linarith only [j.share,j.band,M.h₂,M.h₃]

namespace Root
variable (r₀ : Root x)
include r₀

theorem ratios (j : ScaleFor (one x) M R₀ ℓ) : Ratios M := by
  have hw := Free.contrast_first j (by norm_num [one,datum])
  change -9/50*(M.m₂+M.m₃) = M.m₂-M.m₃ at hw
  have h := j.single
  have hg := j.full
  change M.G*M.m₁/R₀^3=x 0 at h
  change M.G*M.total/R₀^3=x 0+2/9 at hg
  have hu : M.m₁=(9/2*x 0)*(M.m₂+M.m₃) := by
    have hs : M.G*M.m₁=x 0*R₀^3 := (div_eq_iff (pow_ne_zero 3 j.far.ne')).mp h
    have ht : M.G*(M.m₂+M.m₃)=2/9*R₀^3 := by
      rw [Masses.total] at hg
      linarith only [hs,(div_eq_iff (pow_ne_zero 3 j.far.ne')).mp hg]
    apply mul_left_cancel₀ M.grav.ne'
    rw [hs,mul_left_comm M.G,ht]
    ring
  have hb := r₀.coordinates 0
  norm_num [reached,floors,Matrix.cons_val] at hb
  refine ⟨by linarith only [hw],?_⟩
  rw [hu]
  have hm := add_pos M.h₂ M.h₃
  exact ⟨mul_lt_mul_of_pos_right (by linarith only [hb]) hm,
    mul_lt_mul_of_pos_right (by linarith only [hb]) hm⟩

lemma energies :
    -9 < energy (two x) ∧ energy (one x)< -8 ∧
      43/1000 < energy (one x)-energy (two x) ∧
      energy (one x)-energy (two x) < 44/1000 := by
  have h₀ := r₀.coordinates 0
  have h₁ := r₀.coordinates 1
  have h₄ := r₀.coordinates 4
  have h₅ := r₀.coordinates 5
  norm_num [reached,floors,Matrix.cons_val] at h₀ h₁ h₄ h₅
  obtain ⟨_,h,_,_⟩ := r₀.signs
  have hm : 24598/100000*(15737/10000)<x 1*x 5 :=
    (mul_lt_mul_of_pos_right (by linarith only [h₁] : 24598/100000 < x 1)
      (by norm_num : (0:ℝ) < 15737/10000)).trans
    (mul_lt_mul_of_pos_left (by linarith only [h₅]) h)
  have hu : x 1*x 5<246/1000*(158/100) :=
    (mul_lt_mul_of_pos_left (by linarith only [h₅] : x 5 < 158/100) h).trans
    (mul_lt_mul_of_pos_right (by linarith only [h₁]) (by norm_num))
  simp only [Lift.energy,one,two,datum]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hm,hu,h₀,h₄]

end Root

end Known

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
