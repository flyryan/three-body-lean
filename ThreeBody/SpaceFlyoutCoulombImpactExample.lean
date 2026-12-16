module

public import ThreeBody.SpaceFlyoutCoulombImpactCalibration
public import ThreeBody.SpaceFlyoutCoulombOrbitCases

/-! # From three actual impacts at arbitrarily late dates to an inverse result -/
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
open Endpoint.LimitCase

lemma straight : spinSquare system positions velocities = 0 := by
  have hz : total system positions velocities = 0 := by
    rw [total,offset_pos,offset_vel]
    ext i
    fin_cases i <;> norm_num [spin,pair,positions,velocities,
      moment,Ejection.Line.pt]
  rw [spinSquare,hz,norm_zero]
  norm_num

lemma fixed_example (h : Listed M N) (k : Echo.SamePair system N) :
    M.m₁=1 ∧ M.m₂=1 ∧ M.m₃=1 := by
  rcases k with ⟨ha,⟨hb,hc⟩|⟨hc,hb⟩⟩ <;>
    rcases h with rfl|rfl|rfl <;> simp only [system,masses] at ha hb hc <;>
    exact ⟨by solve | exact ha.symm | exact hb.symm | exact hc.symm,
      by solve | exact ha.symm | exact hb.symm | exact hc.symm,
      by solve | exact ha.symm | exact hb.symm | exact hc.symm⟩

def ClosedTest (p : ℝ → ℝ) (s t u : ℝ) :=
  ∀ {N : Masses} {Q V : Triple3} {D : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N Q V D g → N.G=245/968 → N.total=3 → s ∈ D → t ∈ D → u ∈ D →
    p =ᶠ[𝓝 s] inertiaAt N g → p =ᶠ[𝓝 t] inertiaAt N g → p =ᶠ[𝓝 u] inertiaAt N g →
    N.m₁=1 ∧ N.m₂=1 ∧ N.m₃=1 ∧ N.energyOf Q V= -(35/176) ∧ spinSquare N Q V=0

/-- This particular flight exists without a trajectory certificate hypothesis. -/
theorem example_three :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      ∀ T : ℝ, ∃ s t u, T<s ∧ s<t ∧ t<u ∧ s∈D ∧ t∈D ∧ u∈D ∧
        Three (inertiaAt system f) s t u (signature system) (-(35/176)) (√(marker system)) 0 ∧
        ClosedTest (inertiaAt system f) s t u := by
  obtain ⟨D,f,H,ho,hc,_⟩ := Echo.exact_contact
  refine ⟨D,f,H,ho,hc,fun T => ?_⟩
  obtain ⟨s,t,u,hs,ht,hu,hs',ht',hu',_,_,j⟩ := repeated H ho hc T
  rw [Endpoint.LimitCase.energy,straight] at j
  have hd : Echo.Dominant system := by
    rw [Echo.Dominant,Echo.mass_combo]
    norm_num [system]
  refine ⟨s,t,u,hs,ht,hu,hs',ht',hu',j,?_⟩
  intro N Q V D' g H' hg hm h₁ h₂ h₃ g₁ g₂ g₃
  obtain ⟨he,hi,K,hK,k,_⟩ := specialize j H' hg (show N.total=system.total by
    rw [hm]; norm_num [system,Masses.total]) hd h₁ h₂ h₃ g₁ g₂ g₃
  obtain ⟨ha,hb,hc'⟩ := fixed_example hK k
  exact ⟨ha,hb,hc',he.symm,hi.symm⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
