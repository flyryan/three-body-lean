module

public import ThreeBody.SpatialAllRowsLeast
public import ThreeBody.SpaceFlyoutCoulombImpactProgStationary

/-! # Why comparing physical records and testing arbitrary lists differ -/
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

/-- You cannot recognize an arbitrary infinite proposal by checking
a fixed prefix. One later error can invalidate an otherwise exact list,
even if the supplied sequence is eventually zero. -/
theorem false_extension {x : Trial t} (hx : x.hit) (n : ℕ) :
    ∃ (N : ℕ) (J : ℕ → ℝ), n≤N ∧
      (∀ k≤N, Sweep.readings x.size t k=J k) ∧
      Check J N (fun e s => e=x.energy ∧ s=x.spin) ∧
      ¬Check J (N+1) (fun _ _ => True) ∧ ∀ k>N+1, J k=0 := by
  obtain ⟨m,hm⟩ := finite_prefix
  obtain ⟨i,hi⟩ := encode hx
  let N := max n m
  let J := fun k => if k≤N then record i k else if k=N+1 then record i k+1 else 0
  have hj (k : ℕ) (hk : k≤N) : record i k=J k := (ite_eq_left hk).symm
  refine ⟨N,J,le_max_left _ _,fun k hk => (hi.reads k).trans (hj k hk),
    check_iff.mpr ⟨i,hi.possible,⟨hi.signed,hi.square⟩,hj⟩,?_,?_⟩
  · intro h
    obtain ⟨j,_,_,hr⟩ := check_iff.mp h
    have he : record i=record j := hm i j (fun k hk => by
      have hu : k≤N := hk.trans (le_max_right _ _)
      exact (hj k hu).trans (hr k (mem_Iic.mpr (hu.trans (Nat.le_succ _)))).symm)
    have hl := hr (N+1) (mem_Iic.mpr le_rfl)
    rw [←he] at hl
    simp [J] at hl
  intro k hk
  simp [J,show ¬k≤N by omega,hk.ne']

/-- Exact parity of all coefficients when the two velocity projections
are zero. The outer body may have nonzero velocity in space. -/
lemma odd_zero (i : Data) (hp : i.p=0) (hy : i.y=0) (hn : n%2=1) :
    record i n=0 :=
  Program.stationary (u₀:=input i) hp hy (le_refl n) hn

theorem tilted_odd (hn : n%2=1) :
    record Tilted.one n=0 ∧ record Tilted.two n=0 :=
  ⟨odd_zero _ rfl rfl hn,odd_zero _ rfl rfl hn⟩

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
