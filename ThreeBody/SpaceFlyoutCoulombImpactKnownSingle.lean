module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownChoose

/-! # A single degree-ten polynomial for any mass list -/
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
namespace Resolution

namespace Locator

/-- There are four dimensional quantities in the input. The cubic
equation for ℓ has a unique positive solution, common to all roots. -/
theorem admit_iff (hℓ : 0<ℓ) (hc : ℓ^3=9*gm M/2) (hu : n≤19) :
    Admits M n ↔ ∃ t∈candidates (curvature M) (offset M), passes M ℓ n t := by
  constructor
  · intro h
    obtain ⟨d₀,j,k⟩ := h.standard hℓ hc
    exact ⟨-d₀.m,j.candidate k,accepted j k hu⟩
  rintro ⟨t,_,j⟩
  exact ⟨choose M ℓ n t,⟨j.1,j.2.1,j.2.2.1,ℓ,ℓ,j.2.2.2.1⟩,j.2.2.2.2⟩

end Locator

theorem Admits.outlier (h : Admits M n) : Outlier M := by
  obtain ⟨_,hp,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  obtain ⟨_,j,k⟩ := h.standard hp hc
  refine ⟨?_,?_⟩
  · have hx := j.valid.outsider k.r12 k.r14 k.r16
    rw [j.whole,weight,div_lt_iff₀ M.h₁,Masses.total] at hx
    linarith only [hx]
  intro he
  apply j.unequal k
  rw [contrast,Flyout.left,Flyout.right,he,sub_self]

open Ejection.Cycle (masses)

lemma Admits.largest (h : Admits M n) : M.m₂<M.m₁ ∧ M.m₃<M.m₁ := by
  constructor <;> linarith only [h.outlier.1,M.h₂,M.h₃]

theorem single_spectator (ha : M.m₂≤M.m₁) (hb : M.m₃≤M.m₁) :
    Exceptional M n ↔ Admits M n := by
  refine ⟨?_,Or.inl⟩
  rintro (h|h|h)
  · exact h
  · exact (ha.not_gt h.largest.2).elim
  exact (hb.not_gt h.largest.1).elim

theorem first_mass (ha : M.m₂≤M.m₁) (hb : M.m₃≤M.m₁) (hn : 16≤n) (hu : n≤19) :
    Suffices M n ↔ ¬Admits M n := by
  rw [fixed_test M hn hu,single_spectator ha hb]

theorem rotated (M : Masses) (n : ℕ) : Suffices (masses M) n ↔ Suffices M n := by
  by_cases hm : n<16
  · exact iff_of_false (fun h => hm.not_ge (necessary h)) (fun h => hm.not_ge (necessary h))
  by_cases hk : 20≤n
  · exact iff_of_true (suffices_of_twenty _ hk) (suffices_of_twenty _ hk)
  rw [fixed_test _ (by omega) (by omega),fixed_test _ (by omega) (by omega)]
  change (¬(Admits (masses M) n ∨ Admits (masses (masses M)) n ∨ Admits M n)) ↔ _
  unfold Exceptional
  tauto

def heaviest (M : Masses) : Masses :=
  if M.m₂≤M.m₁ ∧ M.m₃≤M.m₁ then M
  else if M.m₃≤M.m₂ then masses M else masses (masses M)

theorem heaviest_first (M : Masses) :
    (heaviest M).m₂≤(heaviest M).m₁ ∧ (heaviest M).m₃≤(heaviest M).m₁ := by
  unfold heaviest
  split_ifs with h k
  · exact h
  · exact ⟨k,le_of_not_gt (fun h' => h ⟨h'.le,k.trans h'.le⟩)⟩
  have h' := le_of_not_ge k
  exact ⟨le_of_not_gt (fun h₀ => h ⟨h'.trans h₀.le,h₀.le⟩),h'⟩

theorem reorder (M : Masses) (n : ℕ) : Suffices (heaviest M) n ↔ Suffices M n := by
  unfold heaviest
  split_ifs
  · rfl
  · exact rotated M n
  exact (rotated _ n).trans (rotated M n)

namespace Locator

/-- For the heaviest-first ordering, take at most ten real roots and
perform one explicit auxiliary test at each. There is no search over
velocity vectors, possible collision dates or competing flights. -/
theorem one_polynomial (M : Masses) (hn : 16≤n) (hu : n≤19)
    (hℓ : 0<ℓ) (hc : ℓ^3=9*gm (heaviest M)/2) :
    Suffices M n ↔
      ∀ t∈candidates (curvature (heaviest M)) (offset (heaviest M)), ¬passes (heaviest M) ℓ n t := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  rw [←reorder M n,first_mass ha hb hn hu,admit_iff hℓ hc hu]
  push Not
  rfl

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
