module

public import ThreeBody.SpatialWindow

/-! # A momentum budget computed before the orbit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

def limit₁ (M : Masses) (e d T : ℝ) (p : Phase) :=
  max ‖mom₁ M p‖ (entryBound M e d) + (c₁ M/d^2 + c₃ M/d^2) * T

def limit₂ (M : Masses) (e d T : ℝ) (p : Phase) :=
  max ‖mom₂ M p‖ (entryBound M e d) + (c₂ M/d^2 + c₁ M/d^2) * T

def limit₃ (M : Masses) (e d T : ℝ) (p : Phase) :=
  max ‖mom₃ M p‖ (entryBound M e d) + (c₃ M/d^2 + c₂ M/d^2) * T

def spectator (M : Masses) (e d T : ℝ) (p : Phase) :=
  max (limit₃ M e d T p) (max (limit₁ M e d T p) (limit₂ M e d T p))

variable (H : Run M e z) (hd : 0 < d) (ht : 0 ≤ t)
  (hp : ∀ u ∈ Icc 0 t, 8*d ≤ R (z u)) (hb : clock M e z t ≤ T)
include H hd ht hp hb

lemma momentum₁ : r₂ (z t) ≤ d → ‖mom₁ M (z t)‖ ≤ limit₁ M e d T (z 0) := by
  intro h
  apply visit H (f := fun u => mom₁ M (z u)) (F := fun u => force₁ M (z u))
    (r₂_continuous.comp H.full.cont) le_rfl ht h _ _ _ _ _ hb
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₁ hd (hp u hu) hg
    exact ((vel₁_continuous M (hd.trans_le a) (hd.trans_le b)).comp
      H.full.cont.continuousAt).const_smul M.m₁
  · exact fun _ _ _ ht => H.mom₁_deriv ht
  · exact fun u hu hg _ => (H.valid u).force₁_bound hd (hp u hu) hg
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₁ hd (hp u hu) hg.le
    exact entry_estimate hd ((H.valid u).momenta hd le_rfl b hg.ge a).1
  obtain ⟨a,b,c'⟩ := strengths M
  positivity

lemma momentum₂ : r₃ (z t) ≤ d → ‖mom₂ M (z t)‖ ≤ limit₂ M e d T (z 0) := by
  intro h
  apply visit H (f := fun u => mom₂ M (z u)) (F := fun u => force₂ M (z u))
    (r₃_continuous.comp H.full.cont) le_rfl ht h _ _ _ _ _ hb
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₂ hd (hp u hu) hg
    exact ((vel₂_continuous M (hd.trans_le a) (hd.trans_le b)).comp
      H.full.cont.continuousAt).const_smul M.m₂
  · exact fun _ _ _ ht => H.mom₂_deriv ht
  · exact fun u hu hg _ => (H.valid u).force₂_bound hd (hp u hu) hg
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₂ hd (hp u hu) hg.le
    exact entry_estimate hd ((H.valid u).momenta hd le_rfl a b hg.ge).2.1
  obtain ⟨a,b,c'⟩ := strengths M
  positivity

lemma momentum₃ : r₁ (z t) ≤ d → ‖mom₃ M (z t)‖ ≤ limit₃ M e d T (z 0) := by
  intro h
  apply visit H (f := fun u => mom₃ M (z u)) (F := fun u => force₃ M (z u))
    (r₁_continuous.comp H.full.cont) le_rfl ht h _ _ _ _ _ hb
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₃ hd (hp u hu) hg
    exact ((vel₃_continuous M (hd.trans_le a) (hd.trans_le b)).comp
      H.full.cont.continuousAt).const_smul M.m₃
  · exact fun _ _ _ ht => H.mom₃_deriv ht
  · exact fun u hu hg _ => (H.valid u).force₃_bound hd (hp u hu) hg
  · intro u hu hg
    obtain ⟨a,b⟩ := (H.valid u).clear₃ hd (hp u hu) hg.le
    exact entry_estimate hd ((H.valid u).momenta hd le_rfl hg.ge a b).2.2
  obtain ⟨a,b,c'⟩ := strengths M
  positivity

theorem outside : Outside M d (spectator M e d T (z 0)) (z t) := by
  refine ⟨?_,?_,?_⟩
  · exact fun h => (momentum₃ H hd ht hp hb h).trans (le_max_left _ _)
  · exact fun h => (momentum₁ H hd ht hp hb h).trans (le_max_of_le_right (le_max_left _ _))
  exact fun h => (momentum₂ H hd ht hp hb h).trans (le_max_of_le_right (le_max_right _ _))

end Horizon

end ThreeBody.Space
