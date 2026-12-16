module

public import ThreeBody.SpatialSimilarityInterval

/-! # The nine-measurement lower bound holds for every positive date and gravity -/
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


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

open Parameters
variable {m : ℕ} {F₀ : Parameters.Sensor}

/-- Give a proposed policy the extra promise that the initial data have
an all-time motion and positive angular momentum magnitude, with the
specified gravity and the first positive collision at the specified date.
Even the finite set of representatives may depend arbitrarily on the input. -/
def FiniteAt (G t : ℝ) (F₀ : Parameters.Sensor) (m : ℕ) :=
  ∀ X : Trial t, Eligible G X → ∃ S : Finset (Trial t),
    ∀ Y : Trial t, Eligible G Y →
      result F₀ (Parameters.signal X) m=result F₀ (Parameters.signal Y) m →
        ∃ Z∈S, Z.same Y

theorem Ambiguous.continuum (h : Ambiguous G t F₀ m) :
    ∃ (k : ℕ) (out : List ℝ) (Z : ℝ → Trial t), k∈Sparse.nine ∧
      (∀ v, Eligible G (Z v)) ∧ (∀ v, result F₀ (Parameters.signal (Z v)) m=out) ∧
      Function.Injective (fun v => Parameters.signal (Z v) k) ∧
      ∀ v w, (Z v).same (Z w) → v=w := by
  obtain ⟨k,hk,out,a,b,hab,hv⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp
    ((Cardinal.mk_Ioo_real hab).trans Cardinal.mk_real.symm).symm
  choose Z hz using fun v : ℝ => hv (e v).val (Ioo_subset_Icc_self (e v).property)
  have hi : Function.Injective (fun v => Parameters.signal (Z v) k) := by
    intro v w h
    exact e.injective (Subtype.ext (((hz v).2.2.symm.trans h).trans (hz w).2.2))
  exact ⟨k,out,Z,hk,fun v => (hz v).1,fun v => (hz v).2.1,hi,
    fun _ _ he => hi ((term_jet _ _ _ _ _).mp (he.all_orders k) k le_rfl)⟩

theorem Ambiguous.infinite (h : Ambiguous G t F₀ m) : ¬FiniteAt G t F₀ m := by
  classical
  intro hs
  obtain ⟨k,out,Z,_,hZ,ho,hi,_⟩ := h.continuum
  obtain ⟨S,hS⟩ := hs (Z 0) (hZ 0)
  have hr (r : ℝ) : ∃ z : ↥S, z.val.same (Z r) := by
    obtain ⟨z,hz,he⟩ := hS (Z r) (hZ r) ((ho 0).trans (ho r).symm)
    exact ⟨⟨z,hz⟩,he⟩
  choose f hf using hr
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := (hf a).all_orders k
    rw [hab] at hh
    exact hi ((term_jet _ _ _ _ _).mp (hh.symm.trans ((hf b).all_orders _)) k le_rfl)
  exact _root_.Infinite.not_finite (Finite.of_injective f hinj)

theorem least (ht : 0<t) (hg : 0<G) :
    IsLeast {m | ∃ policy : List ℝ → ℕ, FiniteAt G t (Parameters.query policy) m} 9 := by
  refine ⟨⟨Parameters.fixed,?_⟩,?_⟩
  · intro X hx
    obtain ⟨S,_,_,hS⟩ := Parameters.upper hx.2.2.2.1
    exact ⟨S,fun Y _ => hS Y⟩
  rintro m ⟨p,hp⟩
  exact le_of_not_gt fun hm => (any_policy ht hg hm p).infinite hp

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
