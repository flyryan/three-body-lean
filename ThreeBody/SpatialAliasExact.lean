module

public import ThreeBody.SpatialAliasLaunch

/-! # The exact mass-ratio criterion for a uniform eight-reading guarantee -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

/-- All possible splits of the colliding mass, at a fixed ratio to
the spectator. Only the observed system must meet the hypotheses. -/
def Universal (q : ℝ) : Prop :=
  ∀ {M : Masses} {P V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {t : ℝ} {d : E},
    ratioOf M=q → MaximalFlight M P V D f → Eligible M P V D f t d →
    EightAlone M P V D f t

/-- Restricting the observation to a first collision in an escaping,
recurrently colliding system gives exactly the same cutoff. -/
def Restricted (q : ℝ) : Prop :=
  ∀ {M : Masses} {P V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {t : ℝ} {d : E},
    ratioOf M=q → M.G=1 → MaximalFlight M P V D f → 0 < t →
    (∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u)) → Eligible M P V D f t d →
    Outcome D f → Contacts f → EightAlone M P V D f t

theorem examples (hq : 0 < q) (h : ¬Safe q) :
    ∃ M N : Masses, ratioOf M=q ∧ M.G=1 ∧ N.G=1 ∧ M.m₂>M.m₃ ∧ N.m₂>N.m₃ ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g w, Example M N P V Q W D F f g t w := by
  obtain ⟨v,l,hl⟩ := failed hq h
  obtain ⟨M,N,hm,data⟩ := hl.construct
  exact ⟨M,N,hm,data.sameG,data.otherG,data.unequal,data.second,data.launch⟩

theorem sufficient (h : Safe q) : Universal q := by
  intro M P V D f t d hm H j
  exact (j.event (Or.inl (hm.symm ▸ h))).alone H

theorem restrict (h : Universal q) : Restricted q := by
  intro M P V D f t d hm _ H _ _ j _ _
  exact h hm H j

theorem necessary (hq : 0 < q) (h : Restricted q) : Safe q := by
  by_contra hh
  obtain ⟨M,N,hm,hg,_,_,_,he⟩ := examples hq hh
  obtain ⟨t,ht,P,V,Q,W,D,F,f,g,w,E⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin) he).exists
  exact E.ambiguous (h hm hg E.one ht E.first E.axial E.escapes.1 E.recurs)

theorem exact_test (hq : 0 < q) : Universal q ↔ Safe q :=
  ⟨fun h => necessary hq (restrict h),sufficient⟩

theorem restricted_test (hq : 0 < q) : Restricted q ↔ Safe q :=
  ⟨necessary hq,fun h => restrict (sufficient h)⟩

theorem counterexample :
    ∃ M N : Masses, ratioOf M=672/100 ∧ M.G=1 ∧ N.G=1 ∧ M.m₂>M.m₃ ∧ N.m₂>N.m₃ ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g w, Example M N P V Q W D F f g t w :=
  examples (by norm_num) Axial.failure

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
