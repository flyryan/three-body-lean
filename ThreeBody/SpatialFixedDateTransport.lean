module

public import ThreeBody.SpatialFixedDateFirst

/-! # First-collision ambiguities survive a prescribed waiting time -/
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

lemma equivalent {X' : Trial t} {Y' : Trial s} (hl : 0<l)
    (hx : Parameters.signal Y=Similarity.change l (Parameters.signal X))
    (hy : Parameters.signal Y'=Similarity.change l (Parameters.signal X')) :
    Y.agrees Y' n ↔ X.agrees X' n := by
  unfold Double.Trial.agrees
  rw [term_jet,term_jet]
  change (∀ k ≤ n, Parameters.signal Y k=Parameters.signal Y' k) ↔
    (∀ k ≤ n, Parameters.signal X k=Parameters.signal X' k)
  rw [hx,hy]
  exact forall_congr' fun k => forall_congr' fun _ =>
    mul_right_inj' (Similarity.positive hl k).ne'

lemma Tie.adjust (h : Tie M n t) (hs : 0<s) : Tie M n s := by
  obtain ⟨x,y,m,m',hx,hy,hj,hk⟩ := h
  obtain ⟨_,hl,ht⟩ := Similarity.scale_exists hs hx.1
  obtain ⟨x',a,b,_,_,c'⟩ := longer hl hs ht hx
  obtain ⟨y',a',b',_,_,d'⟩ := longer hl hs ht hy
  exact ⟨x',y',a.trans m,a'.trans m',b,b',(equivalent hl c' d').mpr hj,
    mt (equivalent hl c' d').mp hk⟩

lemma Tie.blocks (h : Tie M n t) : ¬Suffices M n := by
  obtain ⟨x,y,m,m',hx,_,hj,hk⟩ := h
  unfold Double.Trial.agrees Double.Trial.size at hj hk
  have H := x.valid
  have K := y.valid
  rw [m] at H
  rw [m'] at K
  rw [m,m'] at hj hk
  intro hs
  have ho := (hs H x.inside hx.2.1 K).mp ⟨y.inside,hj⟩
  exact hk ((twenty_orbit H K x.inside hx.2.1).mpr ho).2

def rotate (X : Trial t) : Trial t := ⟨_,_,_,_,_,cycle_maximal X.valid,X.inside⟩

lemma First.rotate' (hx : First X) : First (rotate X) :=
  ⟨hx.1,fun h => hx.2.1 ((Ejection.Cycle.ordinary _).mp h),
    fun u hu => ⟨(hx.2.2 u hu).1,(Ejection.Cycle.ordinary _).mpr (hx.2.2 u hu).2⟩⟩

lemma same (X : Trial t) : (rotate X).size=X.size :=
  funext fun _ => Ejection.Cycle.spread _ _

lemma Tie.cycle (h : Tie M n t) : Tie (masses M) n t := by
  obtain ⟨x,y,m,m',hx,hy,hj,hk⟩ := h
  refine ⟨rotate x,rotate y,congrArg masses m,congrArg masses m',hx.rotate',
    hy.rotate',?_,?_⟩
  · unfold Double.Trial.agrees
    rw [same,same]
    exact hj
  unfold Double.Trial.agrees
  rw [same,same]
  exact hk

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
