module

public import ThreeBody.SpatialAllRowsUniform

/-! # Least finite orders for deciding equality of complete size records -/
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

lemma Controls.lower {x y : Trial t} {m : ℕ} (h : Controls n) (hx : x.hit)
    (ha : x.agrees y m) (hd : ¬x.agrees y (m+1)) : m<n := by
  by_contra! hl
  exact hd (chart_record ((h x y hx).mp (ha.mono hl)) x.valid x.inside _).2

theorem Controls.twenty (h : Controls n) : 20≤n := by
  obtain ⟨M,N,_,_,_,_,_,_,_,_,hp⟩ := Pair.nineteen 1 one_pos
  obtain ⟨t,P,V,f,Q,W,g,j,k,_,_,_,hs⟩ := hp.exists
  exact h.lower hs.two.1 hs.two.2.2.1.1 hs.separate

lemma Controls.increase (h : Controls n) {m : ℕ} (hl : n≤m) : Controls m := by
  intro t x y hx
  exact ⟨fun ha => (h x y hx).mp (ha.mono hl),fun he => (chart_record he x.valid x.inside _).2⟩

lemma Universal.increase (h : Universal n) {m : ℕ} (hl : n≤m) : Universal m := by
  intro t x y
  exact ⟨fun ha => (h x y).mp (ha.mono hl),fun he => (chart_record he x.valid x.inside _).2⟩

/-- The optimal uniform orders exist. They compare complete time
records, without claiming to identify the physical orbit. -/
theorem least :
    ∃ c u : ℕ, 20≤c ∧ c≤u ∧ (∀ n, Controls n ↔ c≤n) ∧ (∀ n, Universal n ↔ u≤n) := by
  classical
  have hc : Controls (Nat.find bound) := Nat.find_spec bound
  have hu : Universal (Nat.find universal) := Nat.find_spec universal
  exact ⟨_,_,hc.twenty,Nat.find_min' bound hu.contact,
    fun n => ⟨Nat.find_min' bound,hc.increase⟩,fun n => ⟨Nat.find_min' universal,hu.increase⟩⟩

/-- At a binary collision, identification by the entire graph is
equivalent to identification by one universal finite prefix. -/
theorem Controls.orbit (h : Controls n) {x : Trial t} (hx : x.hit) :
    (∀ y, x.agrees y n → x.same y) ↔
    ∀ y : Trial t, Signal.SameRecord x.mass y.mass x.life y.life x.path y.path → x.same y :=
  ⟨fun f y k => f y ((h x y hx).mpr k),fun f y k => f y ((h x y hx).mp k)⟩

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
