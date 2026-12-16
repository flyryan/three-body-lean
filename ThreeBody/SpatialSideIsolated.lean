module

public import ThreeBody.SpatialSideUniform

/-! # Universality in the masses and isolation of every false match -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

def seen (u : Triple3 → E) (f : ℝ → Triple3) (x : ℝ) := ‖u (f x)‖^2

lemma accumulating (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (ht : t ∈ D ∩ F)
    {u : Triple3 → E} (hu : smoothEdge u)
    (he : ∃ᶠ x in 𝓝[≠] t, seen u f x = seen u g x) :
    seen u f =ᶠ[𝓝 (0:ℝ)] seen u g := by
  have hf (s) (hs : s ∈ D ∩ F) : Branched (seen u f) s := analytic_clock H ho hs.1 hu.squared
  have hg (s) (hs : s ∈ D ∩ F) : Branched (seen u g) s := analytic_clock K hp hs.2 hu.squared
  have hi := (hf t ht).identity (hg t ht) he
  have hs := (H.flight.interval.ordConnected.inter K.flight.interval.ordConnected).isPreconnected
  exact Signal.Branched.propagate hs hf hg ht hi 0 ⟨H.flight.origin,K.flight.origin⟩

/-- Agreement at distinct physical times accumulating at any interior time,
possibly a collision, forces the whole history to agree. -/
theorem samples (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (ht : t ∈ D ∩ F)
    (he : ∃ᶠ x in 𝓝[≠] t, distances (f x) = distances (g x)) :
    History D F f g := by
  have read {u : Triple3 → E} (hu : smoothEdge u) := accumulating H K ho hp ht hu
  have ha := read smooth_a (he.mono (fun _ h => congrArg (fun y => y.1^2) h))
  have hb := read smooth_b (he.mono (fun _ h => congrArg (fun y => y.2.1^2) h))
  have hc := read smooth_c (he.mono (fun _ h => congrArg (fun y => y.2.2^2) h))
  have hf := dynamics H ho
  have h := (hf.regular 5).1.sizes
  exact (five H K ho hp).mp (observe hf
    ⟨h.a.congr .rfl ha,h.b.congr .rfl hb,h.c.congr .rfl hc⟩)

/-- Unless the inputs match, the times at which the full distance triples
agree have no accumulation point in the common interior, even at contact. -/
theorem isolated (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (hn : ¬Match P V Q W)
    (ht : t ∈ D ∩ F) : ∀ᶠ x in 𝓝[≠] t, distances (f x) ≠ distances (g x) := by
  by_contra he
  exact hn ((inputs H K ho hp).mpr (samples H K ho hp ht he))

/-- Once two launches match, changing all masses and gravity in the same way
for both preserves agreement between the two revised launches. -/
theorem universal {N : Masses} {D' F' : Set ℝ} {f' g' : ℝ → Triple3}
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (H' : MaximalFlight N P V D' f') (K' : MaximalFlight N Q W F' g')
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    History D F f g ↔ History D' F' f' g' :=
  (inputs H K ho hp).symm.trans (inputs H' K' ho hp)

end ThreeBody.Space.Sides
