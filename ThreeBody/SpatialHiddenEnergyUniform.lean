module

public import ThreeBody.SpatialHiddenEnergyRate

/-! # A finite set of possible measurement exponents covers every pair of distinct size histories -/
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


namespace Measurement

/-- The observable exponent at any shared date. The signals must start
with the same observed size and differ somewhere in their histories. -/
structure Critical (q₁ q₂ : ℝ → ℝ) (t : ℝ) (n : ℕ) (c : ℝ) : Prop where
  positive : 0<n
  previous : ∀ i<n, term (chart q₁ t) i=term (chart q₂ t) i
  gap : term (chart q₁ t) n-term (chart q₂ t) n=c
  nonzero : c≠0
  limit : Tendsto (fun s => |q₁ s-q₂ s|/|s-t|^((n:ℝ)/3)) (𝓝[≠] t) (𝓝 |c|)
  sharp : Threshold q₁ q₂ t ((n:ℝ)/3) (|c|/2)

theorem finite {x y : Trial t} {m : ℕ} (hm : Universal m) (hs : x.size t=y.size t)
    (hd : ¬Signal.SameRecord x.mass y.mass x.life y.life x.path y.path) :
    ∃ n≤m, ∃ c, Critical x.size y.size t n c := by
  classical
  let bad := fun i => term (chart x.size t) i≠term (chart y.size t) i
  have h : ∃ i, bad i := by
    by_contra! he
    apply hd
    apply (hm x y).mp
    apply (term_jet _ _ _ _ _).mpr
    exact fun i _ => not_not.mp (he i)
  let n := Nat.find h
  have hn : bad n := Nat.find_spec h
  have hprev : ∀ i<n, term (chart x.size t) i=term (chart y.size t) i :=
    fun i hi => not_not.mp (Nat.find_min h hi)
  have hnm : n≤m := by
    by_contra! ht
    apply hd
    apply (hm x y).mp
    apply (term_jet _ _ _ _ _).mpr
    exact fun i hi => hprev i (hi.trans_lt ht)
  have hpos : 0<n := by
    by_contra! ht
    have he : n=0 := by omega
    exact hn (by simp [he,term_zero,chart,hs])
  let c := term (chart x.size t) n-term (chart y.size t) n
  have hc : c≠0 := sub_ne_zero.mpr hn
  have hp := analytic_chart x.valid (regular_launch x.valid) x.inside
  have hq := analytic_chart y.valid (regular_launch y.valid) y.inside
  have lim := first_term (q₁:=x.size) (q₂:=y.size) hp hq hprev (c:=c) rfl
  exact ⟨n,hnm,c,hpos,hprev,rfl,hc,lim,rate hs (by positivity) (abs_pos.mpr hc) lim⟩

/-- A common finite order bounds the possible noise exponents for all
pairs of distinct graphs, including at ordinary times and at contacts.
The size of the window and the critical multiplier can depend on the pair. -/
theorem all_pairs :
    ∃ m : ℕ, ∀ {t : ℝ} (x y : Trial t), x.size t=y.size t →
      ¬Signal.SameRecord x.mass y.mass x.life y.life x.path y.path →
      ∃ n≤m, ∃ c, Critical x.size y.size t n c := by
  obtain ⟨m,hm⟩ := universal
  exact ⟨m,fun {_} x y hs hd => finite (x:=x) (y:=y) hm hs hd⟩

end Measurement

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
