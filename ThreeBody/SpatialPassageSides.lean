module

public import ThreeBody.SpatialPassageLinear

/-! # Actual derivatives of the three relative position vectors -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
/-- One orientation of each of the three relative positions.
The choice of sign does not affect lengths or speeds. -/
inductive Side
  | BC | AB | AC

def vector : Side → Triple3 → E
  | .BC => pair
  | .AB => sideB
  | .AC => sideC

def distance (f : ℝ → Triple3) (i : Side) (t : ℝ) := ‖vector i (f t)‖

/-- The norm of the velocity of the displacement vector. -/
def rate (f : ℝ → Triple3) (i : Side) (t : ℝ) :=
  ‖deriv (fun u => vector i (f u)) t‖

lemma derivative (i : Side) (h : HasDerivAt f V t) :
    HasDerivAt (fun u => vector i (f u)) (vector i V) t := by
  have ha : HasDerivAt (fun u => (f u).1) V.1 t := h.fst
  have hb : HasDerivAt (fun u => (f u).2.1) V.2.1 t := h.snd.fst
  have hc : HasDerivAt (fun u => (f u).2.2) V.2.2 t := h.snd.snd
  cases i
  · exact pair_deriv h
  · exact ha.sub hb
  exact ha.sub hc

variable (g : Approach M f m C d W)
include g

lemma observed : ∀ᶠ t in atTop, ∀ i : Side, rate f i t = ‖vector i (deriv f t)‖ := by
  let z := g.clock.some
  filter_upwards [regular g,z.late] with t ho hs i
  exact congrArg norm (derivative i ((z.physical hs).regular ho).2.1.hasDerivAt).deriv

theorem simultaneous (T K : ℝ) :
    ∃ t > T, IsLocalMin (lengthAt f) t ∧ Sundman.ordinary (f t) ∧
      ∀ i, K < rate f i t := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (observed g)
  obtain ⟨t,ht,hm,ho,hp,hb,hc⟩ := spikes g (max T S) K
  obtain ⟨hh,hs⟩ := max_lt_iff.mp ht
  refine ⟨t,hh,hm,ho,fun i => ?_⟩
  rw [hS t hs.le i]
  cases i
  · exact hp
  · exact hb
  exact hc

theorem no_limit (i : Side) (v : ℝ) : ¬ Tendsto (rate f i) atTop (𝓝 v) := by
  intro hh
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds (lt_add_one v)))
  obtain ⟨t,ht,_,_,h⟩ := simultaneous g T (v+1)
  exact (h i).not_ge (hT t ht.le).le

end Tidal.Passage

end ThreeBody.Space
