module

public import ThreeBody.SpaceFlyoutCoulombOnlyPair

/-! # A position-only exclusion valid at any ordinary snapshot -/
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
open Ejection.Cycle (labels masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}
open Ejection
open Enclosures hiding Point point
variable {p : Problem}
open Ejection.Cycle (energy)

def areaVec (Q : Triple3) := moment (Q.2.1-Q.1) (Q.2.2-Q.1)

lemma area_rotate (Q : Triple3) : areaVec (labels Q) = areaVec Q := by
  ext i
  fin_cases i <;> simp [areaVec,moment,labels] <;> ring

lemma area_median (Q : Triple3) : moment (pair Q) (median Q) = (2:ℝ) • areaVec Q := by
  ext i
  fin_cases i <;> simp [areaVec,moment,pair,median] <;> ring

lemma difference_median (Q : Triple3) :
    ⟪median Q,pair Q⟫ = ‖Q.2.1-Q.1‖^2 - ‖Q.2.2-Q.1‖^2 := by
  have e : pair Q = (Q.1-Q.2.1) - (Q.1-Q.2.2) := by unfold pair; abel
  rw [median,e,inner_add_left,inner_sub_right,inner_sub_right (Q.1-Q.2.2) (Q.1-Q.2.1) (Q.1-Q.2.2),
    real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm (Q.1-Q.2.2) (Q.1-Q.2.1),
    norm_sub_rev Q.2.1,norm_sub_rev Q.2.2]
  ring

/-- A mirror perpendicular to BC requires both equal masses and equal arms. -/
def Mirror (M : Masses) (P : Triple3) :=
  M.m₂ = M.m₃ ∧ ‖P.2.1-P.1‖ = ‖P.2.2-P.1‖

theorem RepeatTest.geometry (h : RepeatTest M Q V) :
    areaVec Q = 0 ∨ Mirror M Q := by
  rcases h.2 with ⟨ha,_⟩|⟨he,hp,_⟩
  · rw [area_median,smul_eq_zero] at ha
    exact Or.inl (ha.resolve_left two_ne_zero)
  rw [difference_median,sub_eq_zero] at hp
  exact Or.inr ⟨he,le_antisymm (le_of_sq_le_sq hp.le (norm_nonneg _))
    (le_of_sq_le_sq hp.ge (norm_nonneg _))⟩

theorem Returns.geometry (h : Returns D f) (H : MaximalFlight M Q V D f)
    (he : 0 ≤ M.energyOf Q V) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    areaVec (f t) = 0 ∨ Mirror M (f t) :=
  ((finite_iff ho).mp ((snapshot_iff (journey H) (h.outcome H he) ht ho).mp h.contacts)).geometry

theorem Collisions.geometry (h : Collisions D f) (H : MaximalFlight M Q V D f)
    (he : 0 ≤ M.energyOf Q V) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    areaVec (f t) = 0 ∨ Mirror M (f t) ∨ Mirror (masses M) (labels (f t)) ∨
      Mirror (masses (masses M)) (labels (labels (f t))) := by
  rcases collisions_split.mp h with h₁|h₂|h₃
  · exact (h₁.geometry H he ht ho).imp_right Or.inl
  · have hh := h₂.geometry (cycle_maximal H) (by rwa [Ejection.Cycle.energy]) ht
      ((Ejection.Cycle.ordinary _).mpr ho)
    rw [Ejection.Cycle.next,area_rotate] at hh
    exact hh.imp_right (fun a => Or.inr (Or.inl a))
  have hh := h₃.geometry (cycle_maximal (cycle_maximal H)) (by rwa [Ejection.Cycle.energy,Ejection.Cycle.energy]) ht
    ((Ejection.Cycle.ordinary _).mpr ((Ejection.Cycle.ordinary _).mpr ho))
  simp only [Ejection.Cycle.next,area_rotate] at hh
  exact hh.imp_right (fun a => Or.inr (Or.inr a))

end Tidal.LongRange

end ThreeBody.Space
