module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltLimit

/-! # Nineteen indistinguishable orders at a synchronized first binary -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Tilted
/-- For every given positive G, two strictly unequal mass lists give
ordinary starts with simultaneous first contacts. The largest-to-smallest
mass ratio exceeds five in one list and is less than two in the other.
All motions exist for all times in the regularized sense. Both have the
same positive energy and the same nonzero angular momentum vector. -/
theorem order_nineteen (G : ℝ) (hG : 0<G) :
    ∃ M N : Masses,
      M.G=G ∧ N.G=G ∧ M.m₃<M.m₁ ∧ M.m₁<M.m₂ ∧ 5*M.m₃<M.m₂ ∧
      N.m₃<N.m₁ ∧ N.m₁<N.m₂ ∧ N.m₂<2*N.m₃ ∧ Inertia.marker M=Inertia.marker N ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V f Q' V' f',
        RunAt M Q V f t ∧ RunAt N Q' V' f' t ∧
        Difference (inertiaAt M f) (inertiaAt N f') t := by
  obtain ⟨M,_,_,hm,j,hs⟩ := first_system hG
  obtain ⟨N,_,_,hn,k,ht⟩ := second_system hG
  refine ⟨M,N,hm,hn,j.small,j.large,hs,k.small,k.large,ht,j.marker.trans k.marker.symm,?_⟩
  filter_upwards [j.provide,k.provide] with t h₁ h₂
  obtain ⟨Q,V,f,u,h⟩ := h₁
  obtain ⟨Q',V',f',v,h'⟩ := h₂
  exact ⟨Q,V,f,Q',V',f',u,v,compare
    (analytic_chart u.maximal u.ordinary (mem_univ _))
    (analytic_chart v.maximal v.ordinary (mem_univ _)) h h'⟩

open Shooting.Inclined (total)

/-- A form of the lower bound using only the named physical integrals,
two ordinary launches, a common first collision date, and the size signal. -/
theorem ambiguous (G : ℝ) (hG : 0<G) :
    ∃ (M N : Masses) (t : ℝ) (Q V Q' V' : Triple3) (f f' : ℝ → Triple3),
      0<t ∧ M.G=G ∧ N.G=G ∧
      M.m₃<M.m₁ ∧ M.m₁<M.m₂ ∧ 5*M.m₃<M.m₂ ∧
      N.m₃<N.m₁ ∧ N.m₁<N.m₂ ∧ N.m₂<2*N.m₃ ∧
      MaximalFlight M Q V univ f ∧ MaximalFlight N Q' V' univ f' ∧
      (∀ s∈Ico 0 t, Sundman.ordinary (f s) ∧ Sundman.ordinary (f' s)) ∧
      lengthAt f t=0 ∧ lengthAt f' t=0 ∧
      0<M.energyOf Q V ∧ M.energyOf Q V=N.energyOf Q' V' ∧
      total M Q V≠0 ∧ total M Q V=total N Q' V' ∧
      Jet 19 (inertiaAt M f) t (inertiaAt N f') t ∧
      ¬ Jet 20 (inertiaAt M f) t (inertiaAt N f') t := by
  obtain ⟨M,N,hm,hn,b,c,d,l,r,w,_,hx⟩ := order_nineteen G hG
  obtain ⟨t,Q,V,f,Q',V',f',j,k,h⟩ := hx.exists
  refine ⟨M,N,t,Q,V,Q',V',f,f',j.positive,hm,hn,b,c,d,l,r,w,j.maximal,k.maximal,
    fun s hs => ⟨j.first _ hs,k.first _ hs⟩,j.contact.zero,k.contact.zero,?_,
    j.same_energy.trans k.same_energy.symm,?_,j.same_spin.trans k.same_spin.symm,
    h.same,h.split⟩
  · rw [j.same_energy]; exact energy_pos
  rw [j.same_spin]; exact angular_ne

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
