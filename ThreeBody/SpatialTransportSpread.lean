module

public import ThreeBody.SpatialTransportRanking

/-! # Changes in the timing of encounters and their minimum distances -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended

variable {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {a₁ u₁ d₁ a₂ u₂ d₂ : Fin ms.length → ℝ}
  {T : ℝ} {f : ℝ → Triple3} {l y z v : ℚ}

def Precision (ms : List Report) (ws : Fin ms.length → Surface.Ports)
    (l y z v : ℚ) (i : Fin ms.length) :=
  (ws i).b - (ws i).a ≤ l ∧
  (ms.get i).right - (ms.get i).left ≤ y ∧
  (ws i).d - (ws i).c ≤ z ∧
  (ms.get i).upper - (ms.get i).lower ≤ v

instance (i : Fin ms.length) : Decidable (Precision ms ws l y z v i) := by
  unfold Precision
  infer_instance

/-- Any two trajectories satisfying the same list of reports may have
different starting data. Compare the same numbered event on the two. -/
theorem event_spread
    (h : Surface.Profile F 0 T ms ws a₁ u₁ d₁)
    (k : Surface.Profile f 0 T ms ws a₂ u₂ d₂)
    {i : Fin ms.length} (e : Precision ms ws l y z v i) :
    |a₁ i - a₂ i| < (l:ℝ) ∧ |u₁ i - u₂ i| < (y:ℝ) ∧ |d₁ i - d₂ i| < (z:ℝ) ∧
    |distance F (ms.get i).label (u₁ i) -
      distance f (ms.get i).label (u₂ i)| < (v:ℝ) := by
  obtain ⟨ha,hu,hd,hp⟩ := e
  exact ⟨(span (h.entries i) (k.entries i)).trans_le (by exact_mod_cast ha),
    (span (h.bounds i).1 (k.bounds i).1).trans_le (by exact_mod_cast hu),
    (span (h.exits i) (k.exits i)).trans_le (by exact_mod_cast hd),
    (span (h.bounds i).2 (k.bounds i).2).trans_le (by exact_mod_cast hp)⟩

end Newton.Family

end ThreeBody.Space
