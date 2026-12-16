module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeRanges
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeDifference
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeProof
public import ThreeBody.SpaceFlyoutCoulombImpactKnownRate

/-! # Same masses and different energies through order eighteen -/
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

namespace Slope

open Lift
open Shooting.Inclined (total)
variable {x : Point 9} {R₀ : ℝ}

structure Positive (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) (t : ℝ) : Prop where
  maximal : MaximalFlight M Q V univ f
  positive : 0<t
  ordinary : Sundman.ordinary Q
  before : ∀ s∈Ico 0 t, Sundman.ordinary (f s)
  hit : lengthAt f t=0
  size : inertiaAt M f t=1
  slope : 225/1000 < deriv (inertiaAt M f) t ∧ deriv (inertiaAt M f) t < 226/1000

lemma positive_launch {i : Data} (j : Launch i M R₀ ℓ t Q V univ f)
    (hi : i.I=1) (hp : 225/1000 < 2*i.p ∧ 2*i.p < 226/1000) :
    Positive M Q V f t := by
  refine ⟨j.run.maximal,j.run.positive,j.run.ordinary,fun s hs => (j.run.before s hs).2,
    j.run.sight.zero,?_,?_⟩
  · rw [j.run.sight.inertia,j.run.place,Lift.length j.units.far,j.units.weight,hi]
  rw [←Resolution.paired_derivative j.run.maximal (mem_univ t) j.run.sight.zero,
    j.coefficient (by decide)]
  change 225/1000 < 2*i.I*i.p ∧ 2*i.I*i.p < 226/1000
  rwa [hi,mul_one]

/-- The same ordered mass triple, the same gravity, the same contact
date and pair. Both launches are global, have negative energy, and have
positive angular momentum magnitude. -/
structure Witness (M : Masses) (Q V Q' V' : Triple3)
    (f f' : ℝ → Triple3) (t : ℝ) : Prop where
  first : Positive M Q V f t
  second : Positive M Q' V' f' t
  lower : -13 < M.energyOf Q' V'
  upper : M.energyOf Q V < -12
  margin : 51/1000 < M.energyOf Q V-M.energyOf Q' V' ∧
    M.energyOf Q V-M.energyOf Q' V' < 52/1000
  spin : 0 < ‖total M Q V‖^2 ∧ ‖total M Q V‖^2 < ‖total M Q' V'‖^2
  series : Difference (inertiaAt M f) (inertiaAt M f') t

lemma Witness.energy_ne (a₀ : Witness M Q V Q' V' f f' t) :
    M.energyOf Q V≠M.energyOf Q' V' := by linarith only [a₀.margin]

lemma same_scale (j : ScaleFor (one x) M R₀ ℓ) :
    ScaleFor (two x) M R₀ ℓ :=
  ⟨j.far,j.close,j.weight,j.cusp,j.full,j.single,j.cube,j.shift,j.mix⟩

namespace Root
variable (r₀ : Root x)
include r₀

theorem witness (j : Launch (one x) M R₀ ℓ t Q V D f)
    (l : Launch (two x) M R₀ ℓ t Q' V' D' f') :
    Witness M Q V Q' V' f f' t := by
  obtain ⟨_,h₁,_,h₅⟩ := r₀.signs
  have hu : 0<2*x 1*x 5 := by positivity
  have hq : 225/1000 < 2*x 6 ∧ 2*x 6 < 226/1000 := by
    have hb := r₀.coordinates 6
    norm_num [reached,floors,Matrix.cons_val] at hb
    constructor <;> linarith only [hb]
  have hd := j.global r₀.strict.1
  have hd' := l.global r₀.strict.2
  subst D D'
  refine ⟨positive_launch j rfl hq,positive_launch l rfl hq,?_,?_,?_,?_,r₀.difference j l⟩
  · rw [l.run.total]
    exact r₀.energies.1
  · rw [j.run.total]
    exact r₀.energies.2.1
  · rw [j.run.total,l.run.total]
    exact r₀.energies.2.2
  rw [j.vector,l.vector,j.allowed.angular_sq,l.allowed.angular_sq]
  have hq' : x 6^2<x 4 := r₀.strict.1
  simp only [Lift.spin,one,two,one_pow,one_mul]
  constructor <;> linarith only [hq',hu]

theorem provide {G : ℝ} (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Ratios M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness M Q V Q' V' f f' t := by
  obtain ⟨M,R,_,he,u₀,h₀⟩ := r₀.allowed.1.provide hG
  refine ⟨M,he,r₀.ratios u₀,?_⟩
  have hx : 0 < ‖point R‖ := by rw [Lift.length u₀.far]; exact u₀.far
  have hh := Fork.actual M (Lift.energy (two x)) hx (Lift.velocity (two x) R) r₀.allowed.2.unit
  filter_upwards [h₀,hh] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨Q,V,D,f,k⟩ := ht'
  exact ⟨_,_,Q,V,_,f,r₀.witness j ⟨r₀.allowed.2,same_scale u₀,k⟩⟩

end Root

/-- With the energy and angular momentum withheld, order eighteen
need not determine even the energy at fixed masses and gravity. -/
theorem eighteen (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Ratios M ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness M Q V Q' V' f f' t := by
  obtain ⟨_,h⟩ := exists_root
  exact h.provide hG

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
