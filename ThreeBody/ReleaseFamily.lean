module

public import ThreeBody.AllBinary

/-! # A continuous choice of reference placement for each starting triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

lemma rank (X : Domain E M h) (A : Axes E) :
    triangle (A.render X.val) ∧ M.binding (A.render X.val) = h ∧ distances (A.render X.val) = X.val := by
  obtain ⟨Q,hq,hb,he⟩ := X.property
  rw [← he]
  have hu := A.actual hq
  exact ⟨hu.rank.mpr hq,(hu.binding M).trans hb,distances_eq.mpr hu⟩

lemma render_cont (A : Axes E) (M : Masses) (h : ℝ) :
    Continuous (fun X : Domain E M h => A.render X.val) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  have hq := rank X A
  have hc : ContinuousAt A.render X.val := by
    have hn := A.continuous hq.1
    rw [hq.2.2] at hn
    exact hn
  exact hc.comp (val_cont M h).continuousAt

structure Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) (h : ℝ) where
  T : Domain E M h → ℝ
  q : Domain E M h → ℝ → Bodies E
  v : Domain E M h → ℝ → Bodies E
  path : ∀ X, FirstContact M (T X) (q X) (v X)
  start : Continuous (fun X => q X 0)
  energy : ∀ X, M.binding (q X 0) = h
  data : ∀ X, distances (q X 0) = X.val

def family [CompleteSpace E] (A : Axes E) (M : Masses) (h : ℝ) : Family E M h := by
  choose q v he hg using fun X : Domain E M h => first_contact M (rank X A).1
  refine ⟨fun X => horizon M (A.render X.val),q,v,hg,?_,?_,?_⟩
  · simp_rw [he]
    exact render_cont A M h
  · intro X
    rw [he]
    exact (rank X A).2.1
  intro X
  rw [he]
  exact (rank X A).2.2

namespace Family
variable (P : Family E M h)

theorem positive_time (X : Domain E M h) : 0 < P.T X := (P.path X).time

theorem cap (X : Domain E M h) : P.T X < timeBound M h := by
  have hg := (P.path X).time_lt
  rwa [P.energy] at hg

theorem duration_continuous [CompleteSpace E] : Continuous P.T := by
  have hp : P.T = fun X => horizon M (P.q X 0) := funext (fun X => (P.path X).time_eq)
  rw [hp]
  apply continuous_iff_continuousAt.mpr
  intro X
  exact (horizon_continuous M ((P.path X).rank _ (left_mem_Ico.mpr (P.positive_time X)))).comp
    (f := fun y => P.q y 0) P.start.continuousAt

lemma at_end [CompleteSpace E] (X : Domain E M h) : distances (P.q X (P.T X)) = firstMap X :=
  ((firstMap_iff X _).mpr ⟨_,_,_,P.path X,P.energy X,P.data X,rfl⟩).symm

end Family

end Slice

end ThreeBody.Release
