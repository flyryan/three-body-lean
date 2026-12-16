module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownConflict

/-! # Reduction of exceptional fixed mass triples to finitely many scalar systems -/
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

theorem Reflected.admits {i j : Data} {R : ℝ} (h : Reflected i j)
    (hi : Lift.ScaleFor i M R ℓ) (hn : 16≤n)
    (he : ∀ k≤n, i.coefficient k=j.coefficient k) :
    Admits M n := by
  refine ⟨encode i j,⟨h.valid,?_,?_,R,ℓ,?_⟩,Frame.level_necessary h.valid hn ?_⟩
  · rw [h.read_positive]; exact h.first
  · rw [h.read_negative]; exact h.second
  · rw [h.read_positive]; exact hi
  rw [h.read_positive,h.read_negative]
  exact he

lemma Reads.admits {R R' : ℝ} {i j : Data}
    (hi : Reads M R ℓ e p s i) (hj : Reads M R' ℓ e' q t j)
    (hn : 16≤n) (hu : n≤19) (h : Jet n p s q t) (he : e≠e') : Admits M n := by
  have hc : ∀ k≤n, i.coefficient k=j.coefficient k := by
    intro k hk
    have hl : k≤20 := by omega
    rw [←hi.exact_row _ hl,←hj.exact_row _ hl]
    exact (term_jet _ _ _ _ _).mp h k hk
  have hm := matching hi.possible hj.possible hi.scale hj.scale
    (fun k hk => hc k (hk.trans hn))
  rcases hm.either with hm'|hm'|hm'
  · rw [hi.energy,hj.energy] at hm'
    exact (he hm').elim
  · exact hm'.admits hi.scale hn hc
  exact hm'.admits hj.scale hn (fun k hk => (hc k hk).symm)

lemma paired_test (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : lengthAt f s=0) (hn : 16≤n) (hu : n≤19)
    (h : Jet n (inertiaAt M f) s (inertiaAt M f') t) (he : M.energyOf Q V≠M.energyOf Q' V') :
    Admits M n := by
  obtain ⟨_,_,_,hr,hg⟩ := (h.mono (by omega : 4≤n)).relocate
    (Site.mk H.flight hs hb) K ht (recordAt H (regular_launch H) hs)
    (recordAt K (regular_launch K) ht)
  obtain ⟨_,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  rw [hr.inertia] at h
  rw [hr.energy] at he
  obtain ⟨_,hi⟩ := available H hs hb hL cL
  obtain ⟨_,hj⟩ := available (hr.maximal K) ht hg hL cL
  exact hi.admits hj hn hu h he

open Ejection.Cycle (masses)

/-- Search all choices of the colliding pair. All continuous variables
in this test are scalars, with only rational operations, equalities and
order comparisons. -/
def Exceptional (M : Masses) (n : ℕ) : Prop :=
  Admits M n ∨ Admits (masses M) n ∨ Admits (masses (masses M)) n

theorem Exceptional.occurs (h : Exceptional M n) (hn : n≤19) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Conflict M n t := by
  rcases h with h|h|h
  · exact h.conflict hn
  · exact (h.conflict hn).mono fun _ ht => ht.cycle.cycle
  exact (h.conflict hn).mono fun _ ht => ht.cycle

theorem Conflict.exceptional (h : Conflict M n t) (hn : 16≤n) (hu : n≤19) :
    Exceptional M n := by
  obtain ⟨_,_,_,_,_,_,_,_,H,K,hs,ht,hb,hj,he⟩ := h
  obtain ⟨_,⟨h₀,_⟩|⟨h₀,_⟩|⟨h₀,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · exact Or.inl (paired_test H K hs ht (collision_gap h₀) hn hu hj he)
  · exact Or.inr (Or.inl (paired_test (cycle_maximal H) (cycle_maximal K) hs ht
      (collision_gap h₀) hn hu (tied_back hj) (energies_back he)))
  exact Or.inr (Or.inr (paired_test (cycle_maximal (cycle_maximal H))
    (cycle_maximal (cycle_maximal K)) hs ht (collision_gap h₀) hn hu
    (tied_back (tied_back hj)) (energies_back (energies_back he))))

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
