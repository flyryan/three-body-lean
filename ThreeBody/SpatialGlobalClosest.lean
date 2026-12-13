module

public import ThreeBody.SpaceNewtonEventResult

/-! # A unique closest approach on the entire closed time interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {τ : Fin ms.length → ℝ}

/-- A strict global comparison, including both endpoints. -/
def ClosestOn (F : ℝ → Triple3) (s e : ℝ) (p : Pair) (t : ℝ) :=
  ∀ q, ∀ x ∈ Icc s e, q ≠ p ∨ x ≠ t → distance F p t < distance F q x

def Wins (ms : List Report) (j : Fin ms.length) :=
  (ms.get j).upper < 3/5 ∧ ∀ i, i ≠ j → (ms.get j).upper < (ms.get i).lower

instance (ms : List Report) (j : Fin ms.length) : Decidable (Wins ms j) := by
  unfold Wins
  infer_instance

theorem closestOn (he : Episodes F s e ms τ)
    (hl : Safe F s) (hr : Safe F e) {j : Fin ms.length} (hw : Wins ms j) :
    ClosestOn F s e (ms.get j).label (τ j) := by
  intro q x hx hne
  have hs := (he.bounds j).2.2
  by_cases hd : distance F q x < 3/5
  · have hm : x ∈ CloseTimes F s e :=
      ⟨⟨lt_of_le_of_ne hx.1 (by intro h; exact hd.not_ge (by rw [← h]; exact hl q)),
        lt_of_le_of_ne hx.2 (by intro h; exact hd.not_ge (by rw [h]; exact hr q))⟩,q,hd⟩
    obtain ⟨i,hi⟩ := he.all x hm
    have hc := mem_connectedComponentIn hm
    rw [hi] at hc
    have hq := (he.pair i x hc q).mp hd
    subst q
    by_cases hij : i = j
    · subst i
      exact he.minimum j x hc (hne.resolve_left (not_not.mpr rfl))
    have hu := (Rat.cast_lt (K := ℝ)).mpr (hw.2 i hij)
    have hv := hs.trans (hu.trans (he.bounds i).2.1)
    by_cases hxt : x = τ i
    · rwa [hxt]
    exact hv.trans (he.minimum i x hc hxt)
  have hu : ((ms.get j).upper : ℝ) < 3/5 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hw.1
  exact (hs.trans hu).trans_le (le_of_not_gt hd)

end Newton.Extended

end ThreeBody.Space
