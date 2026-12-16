module

public import ThreeBody.SpatialAllRowsGlobal

/-! # From arbitrarily long realizable prefixes to one physical motion -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


open Program (input coefficient batch)
variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

/-- Every finite portion can be attained separately if and only if the
same data attain all requested orders at once. No compact parameter
box, tolerances or uniform times are assumed. -/
theorem consistency (J : ℕ → ℝ) (A : Set ℕ) (K : ℝ → ℝ → Prop) :
    (∀ n, Fits J (A ∩ Iic n) K) ↔ Fits J A K := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := finite_test A
    obtain ⟨i,hi,hk,hr⟩ := h n
    refine ⟨i,hi,hk,?_⟩
    intro m hm
    obtain ⟨j,_,_,ht⟩ := h (max n m)
    have he : ∀ l∈A, l≤n → record i l=record j l := by
      intro l hl he
      exact (hr l ⟨hl,he⟩).trans (ht l ⟨hl,he.trans (le_max_left _ _)⟩).symm
    exact (hn i j he m hm).trans (ht m ⟨hm,mem_Iic.mpr (le_max_right n m)⟩)
  rintro ⟨i,hi,hk,hr⟩ n
  exact ⟨i,hi,hk,fun m hm => hr m hm.1⟩

theorem every_prefix (J : ℕ → ℝ) (K : ℝ → ℝ → Prop) :
    (∀ n, Check J n K) ↔ Fits J univ K := by
  simpa only [check_iff,univ_inter] using consistency J univ K

theorem common_motion (J : ℕ → ℝ) (K : ℝ → ℝ → Prop) (hG : 0<G) :
    (∀ n, ∃ t, ∃ x : Trial t, x.hit ∧ K x.energy x.spin ∧
      ∀ m≤n, Sweep.readings x.size t m=J m) ↔
    ∀ᶠ t in 𝓝[>] (0:ℝ), Produces J univ K G t := by
  rw [←all_orders _ _ _ hG,←every_prefix]
  constructor
  · intro h n
    obtain ⟨t,x,hx,hk,hr⟩ := h n
    exact check_iff.mpr (of_measurements hx hk hr)
  intro h n
  obtain ⟨t,x,_,_,hx,_,hk,hr⟩ := ((batch_criterion J n K hG).mp (h n)).exists
  exact ⟨t,x,hx,hk,hr⟩

/-- Any record that no physical collision can realize has a finite
inconsistent part. This does not presume that one universal prefix
could reject every spurious infinite list. -/
theorem obstruction (h : ¬Fits J univ K) : ∃ n, ¬Check J n K :=
  not_forall.mp (mt (every_prefix J K).mp h)

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
