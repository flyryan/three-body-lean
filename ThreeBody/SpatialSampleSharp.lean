module

public import ThreeBody.SpatialSampleMiddle
public import ThreeBody.SpatialMassInputsExamples

/-! # The five sharp exponents for one ordinary measurement after six coefficients -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Resolution (Suffices)
open ThreeBody.Space.RootSigns.Classify (order)

/-- Both the upper bound for all contacts and rivals at the first
contact are part of the certificate. -/
def Sharp (M : Masses) (t : ℝ) (k : ℕ) : Prop :=
  0<k ∧ Works M t k ∧ Conflict M t (k-1)

theorem Sharp.iff (h : Sharp M t n) : Enough M t α ↔ (n:ℝ)/3≤α := by
  refine ⟨fun he => ?_,upper h.2.1⟩
  simpa only [Nat.sub_add_cancel h.1] using lower h.2.2 he

theorem Sharp.unique (h : Sharp M t n) (k : Sharp M t m) : n=m := by
  have hn := h.iff.mp (k.iff.mpr le_rfl)
  have hm := k.iff.mp (h.iff.mpr le_rfl)
  exact_mod_cast (show (n:ℝ)=(m:ℝ) by linarith)

theorem thirds (hm : Equal M) (ht : 0<t) : Sharp M t 13 :=
  ⟨by decide,equal hm t,short M ht⟩

theorem fifth (hm : ¬Equal M) (ht : 0<t) (h : Suffices M 16) : Sharp M t 15 :=
  ⟨by decide,already h t,unequal hm ht⟩

theorem high (ht : 0<t) (hn : 17≤n) (h : ∀ m, Suffices M m ↔ n≤m) : Sharp M t n :=
  ⟨by omega,works_of_order ((h n).mpr le_rfl) t,
    conflict ht (mt (h _).mp (by omega)) (by omega)⟩

lemma low (hm : Equal M) : Suffices M 16 := by
  refine (Resolution.sixteen_iff ?_).mpr le_rfl
  apply Resolution.range_of_bounds <;> linarith only [hm.1,hm.2,M.h₁]

open Classical in
def index (M : Masses) (n : ℕ) := if Equal M then 13 else if n=16 then 15 else n

theorem sharp (ht : 0<t) (h : ∀ m, Suffices M m ↔ n≤m) : Sharp M t (index M n) := by
  unfold index
  split
  · exact thirds ‹_› ht
  split
  · next hn => exact fifth ‹_› ht ((h 16).mpr hn.le)
  have hn := Resolution.necessary ((h n).mpr le_rfl)
  exact high ht (by omega) h

theorem rational {a₀ b₀ c₀ : ℚ} (hs : 0<s) (ht : 0<t)
    (ha : M.m₁=s*a₀) (hb : M.m₂=s*b₀) (hc : M.m₃=s*c₀) :
    Sharp M t (index M (order a₀ b₀ c₀)) :=
  sharp ht (Prescribed.units hs ha hb hc)

theorem list (M : Masses) (ht : 0<t) :
    Sharp M t 13 ∨ Sharp M t 15 ∨ Sharp M t 18 ∨ Sharp M t 19 ∨ Sharp M t 20 := by
  by_cases hm : Equal M
  · exact .inl (thirds hm ht)
  right
  rcases Resolution.mass_list M with h|h|h|h
  · exact .inl (fifth hm ht ((h _).mpr le_rfl))
  · exact .inr (.inl (high ht (by decide) h))
  · exact .inr (.inr (.inl (high ht (by decide) h)))
  exact .inr (.inr (.inr (high ht (by decide) h)))

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
