module

public import ThreeBody.SpatialFixedDateTransport

/-! # Realizing an algebraic tie with no earlier collision -/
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


namespace Dates
open Resolution Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

lemma from_admits (h : Admits M n) (hn : n≤19) (hs : 0<s) : Tie M n s := by
  obtain ⟨d₀,j,k⟩ := h
  obtain ⟨R,ℓ,hp,hq⟩ := j.second
  obtain ⟨t,⟨_,_,_,_,a⟩,⟨_,_,_,_,b⟩⟩ := ((at_scale j.first hp).and
    (at_scale j.other hq)).exists
  refine Tie.adjust (t:=t) ⟨a.trial,b.trial,rfl,rfl,
    ⟨a.run.positive,a.hit,a.run.before⟩,⟨b.run.positive,b.hit,b.run.before⟩,?_,?_⟩ hs
  · unfold Double.Trial.agrees Double.Trial.size Launch.trial
    dsimp only
    rw [term_jet]
    intro m hm
    rw [a.coefficient (by omega),b.coefficient (by omega)]
    exact Frame.level_sufficient j.valid k hn m hm
  intro hj
  have h := twenty_energy a.run.maximal b.run.maximal a.run.sight.here b.run.sight.here
    a.hit hj
  rw [a.run.total,b.run.total] at h
  have hw := Frame.separated j.valid
  linarith only [hw.1,hw.2,h]

lemma from_exception (h : Exceptional M n) (hn : n≤19) (hs : 0<s) : Tie M n s := by
  rcases h with h|h|h
  · exact from_admits h hn hs
  · exact (from_admits h hn hs).cycle.cycle
  exact (from_admits h hn hs).cycle

lemma small (M : Masses) (hn : n<16) (hs : 0<s) : Tie M n s := by
  obtain ⟨x,y,d,w,hh⟩ := Fork.sixteen_sharp M 0
  obtain ⟨t,P,V,D,f,Q,W,F,g,j,k,hj,hk,_⟩ := hh.exists
  let X : Trial t := ⟨M,P,V,D,f,j.maximal,j.sight.here⟩
  let Y : Trial t := ⟨M,Q,W,F,g,k.maximal,k.sight.here⟩
  exact Tie.adjust (t:=t) ⟨X,Y,rfl,rfl,
    ⟨j.positive,(labels_split f t).mpr (Or.inl j.sight.zero),j.before⟩,
    ⟨k.positive,(labels_split g t).mpr (Or.inl k.sight.zero),k.before⟩,
    hj.mono (by omega),fun h => hk (h.mono (by decide))⟩ hs

/-- Giving the observer a specific date and the promise of a first
collision never helps with the worst case for any fixed mass list. -/
theorem first_iff (M : Masses) (n : ℕ) (hs : 0<s) :
    Suffices M n ↔ ¬Tie M n s := by
  refine ⟨fun h h' => h'.blocks h,fun h => ?_⟩
  by_cases h₀ : n<16
  · exact (h (small M h₀ hs)).elim
  by_cases h₁ : 20≤n
  · exact suffices_of_twenty M h₁
  exact (fixed_test M (by omega) (by omega)).mpr fun he =>
    h (from_exception he (by omega) hs)

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
