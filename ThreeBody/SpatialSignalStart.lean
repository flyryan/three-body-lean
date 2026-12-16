module

public import ThreeBody.SpatialSignalNaming

/-! # A fixed scale, permutation and frame for the entire orbit -/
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

/-- A test on two initial states. The second may be expressed in a different
scale and name order. Both position and velocity must use the same isometry. -/
def SameStart (M N : Masses) (P V Q W : Triple3) : Prop :=
  ∃ (s : ℝ) (B : Masses) (k : Naming), Scale s N B ∧ k.body B=M ∧
    Equivalent P V (k.apply (s • Q)) (k.apply (s • W))

/-- A single choice of the scale, labels and inertial frame for every time. -/
def SameOrbit (M N : Masses) (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3) : Prop :=
  ∃ (s : ℝ) (B : Masses) (k : Naming), Scale s N B ∧ k.body B=M ∧
    Together P V (k.apply (s • Q)) (k.apply (s • W)) D F f (fun t => k.apply (s • g t))

lemma SameOrbit.start (h : SameOrbit M N P V Q W D F f g) : SameStart M N P V Q W := by
  obtain ⟨s,B,k,hs,hb,_,R,x,y,hx,hy,_⟩ := h
  exact ⟨s,B,k,hs,hb,R,x,y,hx,hy⟩

theorem SameStart.orbit (h : SameStart M N P V Q W)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    SameOrbit M N P V Q W D F f g := by
  obtain ⟨s,B,k,hs,hb,hp'⟩ := h
  obtain ⟨u,L,hu⟩ := hs.maximal K hq
  have hi := k.maximal L
  rw [hb] at hi
  have hj := (k.ordinary _).mpr ((Scale.regular_iff hs.pos _).mpr hq)
  obtain ⟨hd,R,x,y,hx,hy,he⟩ := (together_iff H hi hp hj).mpr hp'
  refine ⟨s,B,k,hs,hb,hd,R,x,y,hx,hy,?_⟩
  intro t ht
  exact (he t ht).trans (congrArg k.apply (hu t (hd ▸ ht)))

lemma SameOrbit.size (h : SameOrbit M N P V Q W D F f g) :
    EqOn (inertiaAt M f) (inertiaAt N g) D := by
  obtain ⟨s,B,k,hs,hb,_,R,x,y,_,_,he⟩ := h
  intro t ht
  dsimp only at he
  unfold inertiaAt
  calc
    M.spread (f t) = M.spread (k.apply (s • g t)) := by
      rw [←he t ht,shift_spread,Ejection.Frame.spread]
    _ = N.spread (g t) := by rw [←hb,k.spread,hs.spread]

theorem SameStart.record (h : SameStart M N P V Q W)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) :
    Signal.SameRecord M N D F f g := by
  have he := (h.orbit H K hp hq).size
  refine Signal.from_samples H K hp hq ⟨H.flight.origin,K.flight.origin⟩ ?_
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds H.flight.origin)] with t ht
  exact he ht

end ThreeBody.Space.Tidal.LongRange.Impact
