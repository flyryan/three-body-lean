module

public import ThreeBody.SpatialPrefixRealize

/-! # The exact finite versus continuum alternative before the universal threshold -/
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

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

open Continuum Turning

/-- Real-indexed, physically distinct alternatives at a common first
collision, all agreeing with the supplied observations. -/
def Many (J : Coeff) (n : ℕ) (G : ℝ) : Prop :=
  ∃ (M : Masses) (I₀ d₀ H₀ : ℝ) (L : E), M.G=G ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Z : ℝ → Trial t,
      (∀ r, Profile M I₀ d₀ H₀ L (Z r)) ∧
      (∀ r, ∀ m≤n, Sweep.readings (Z r).size t m=J m) ∧
      Function.Injective (fun r => Sweep.readings (Z r).size t 16) ∧
      ∀ r s, (Z r).same (Z s) → r=s

lemma many (h : Allows J n) (hg : 0<G) : Many J n G := by
  obtain ⟨i,hi,hf⟩ := h
  obtain ⟨M,R,ℓ,hm,hs⟩ := hi.possible.masses hg
  have hh := common_time (nontrivial hi.possible hf)
    (P:=fun x t => ∃ X : Trial t,
      Profile M i.I (2*i.I*i.p) (energy i) (angular i) X ∧
        (∀ m≤n, Sweep.readings X.size t m=J m) ∧ Sweep.readings X.size t 16=x)
    (fun _ hx => free_realize hi hf hs (Ioo_subset_Icc_self hx))
  obtain ⟨g,hg',_,ht⟩ := hh
  refine ⟨M,i.I,2*i.I*i.p,energy i,angular i,hm,?_⟩
  filter_upwards [ht] with t h
  choose Z hz using h
  have hf' : Function.Injective (fun r => Sweep.readings (Z r).size t 16) := by
    intro a b he
    exact hg' ((hz a).2.2.symm.trans (he.trans (hz b).2.2))
  exact ⟨Z,fun r => (hz r).1,fun r => (hz r).2.1,hf',
    fun _ _ he => hf' ((term_jet _ _ _ _ _).mp (he.all_orders 16) 16 le_rfl)⟩

lemma Many.unbounded (h : Many J n G) (m : ℕ) : ¬ Limits (Actual J n) m := by
  classical
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  obtain ⟨t,Z,hZ,hj,hi,_⟩ := h.exists
  rintro ⟨s,_,hs⟩
  have hx (r : ℝ) : (Z r).hit := (labels_split _ _).mpr (Or.inl (hZ r).pair)
  let f : ℝ → ↥s := fun r => ⟨_,hs _ ⟨t,Z r,hx r,hj r,rfl⟩⟩
  have hu : Function.Injective f := fun _ _ he => hi (congrArg Subtype.val he)
  exact _root_.Infinite.not_finite (Finite.of_injective f hu)

/-- There is no intermediate size of ambiguity. Either every compatible
sixteenth coefficient lies in one finite set, or a continuum occurs
for all sufficiently short waits with gravity prescribed. -/
theorem dichotomy (hl : 14≤n) (hu : n≤15) (hg : 0<G) :
    (Allows J n ↔ Many J n G) ∧
    (¬Allows J n ↔ Limits (Actual J n) 240) ∧
    (¬Allows J n ↔ ∃ k, Limits (Actual J n) k) := by
  refine ⟨⟨fun h => many h hg,?_⟩,
    ⟨finite_values hl hu,fun h he => (many he hg).unbounded _ h⟩,
    ⟨fun h => ⟨_,finite_values hl hu h⟩,?_⟩⟩
  · exact fun h => Classical.byContradiction fun hf => h.unbounded _ (finite_values hl hu hf)
  rintro ⟨k,hk⟩ he
  exact (many he hg).unbounded k hk

theorem explicit (J : Coeff) (hg : 0<G) :
    Many J 15 G ↔ passes J (root J) ∨ passes J (-root J) :=
  (dichotomy (by decide : 14≤15) le_rfl hg).1.symm.trans (test J)

theorem finite_orbits (hX : X.hit)
    (hf : ¬passes (Sweep.readings X.size t) (root (Sweep.readings X.size t)))
    (hn : ¬passes (Sweep.readings X.size t) (-root (Sweep.readings X.size t))) :
    Covered X 15 240 :=
  bounded hX (by decide) le_rfl (mt (test _).mp (not_or_intro hf hn))

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
