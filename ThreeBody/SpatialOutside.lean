module

public import ThreeBody.SpatialImpulse

/-! # Control through any number and order of visits to the three close-pair regions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def entryBound (M : Masses) (e d : ℝ) := Real.sqrt (cap M e d / d)

lemma entry_estimate {x : E} (hd : 0 < d) (h : d * ‖x‖^2 ≤ cap M e d) :
    ‖x‖ ≤ entryBound M e d :=
  Real.le_sqrt_of_sq_le ((le_div_iff₀' hd).mpr h)

namespace Run
variable (H : Run M e z) (hd : 0 < d) (hs : 0 ≤ S)
  (hp : ∀ t ≥ S, 8*d ≤ R (z t)) (hb : ∀ t, clock M e z t ≤ c)
include H hd hs hp hb

lemma outside₁ :
    ∃ b : ℝ, ∀ t ≥ S, r₂ (z t) ≤ d → ‖mom₁ M (z t)‖ ≤ b := by
  refine ⟨max ‖mom₁ M (z S)‖ (entryBound M e d) + (c₁ M/d^2 + c₃ M/d^2) * c,?_⟩
  intro t ht h
  apply H.visit (f := fun u => mom₁ M (z u)) (F := fun u => force₁ M (z u))
    (r₂_continuous.comp H.full.cont) hs ht h _ _ _ _ _ (hb t)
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

lemma outside₂ :
    ∃ b : ℝ, ∀ t ≥ S, r₃ (z t) ≤ d → ‖mom₂ M (z t)‖ ≤ b := by
  refine ⟨max ‖mom₂ M (z S)‖ (entryBound M e d) + (c₂ M/d^2 + c₁ M/d^2) * c,?_⟩
  intro t ht h
  apply H.visit (f := fun u => mom₂ M (z u)) (F := fun u => force₂ M (z u))
    (r₃_continuous.comp H.full.cont) hs ht h _ _ _ _ _ (hb t)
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

lemma outside₃ :
    ∃ b : ℝ, ∀ t ≥ S, r₁ (z t) ≤ d → ‖mom₃ M (z t)‖ ≤ b := by
  refine ⟨max ‖mom₃ M (z S)‖ (entryBound M e d) + (c₃ M/d^2 + c₂ M/d^2) * c,?_⟩
  intro t ht h
  apply H.visit (f := fun u => mom₃ M (z u)) (F := fun u => force₃ M (z u))
    (r₁_continuous.comp H.full.cont) hs ht h _ _ _ _ _ (hb t)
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

theorem outside :
    ∃ b : ℝ, ∀ t ≥ S, Outside M d b (z t) := by
  obtain ⟨b₁,h₁⟩ := H.outside₁ hd hs hp hb
  obtain ⟨b₂,h₂⟩ := H.outside₂ hd hs hp hb
  obtain ⟨b₃,h₃⟩ := H.outside₃ hd hs hp hb
  refine ⟨max b₃ (max b₁ b₂),fun u hu => ⟨?_,?_,?_⟩⟩
  · exact fun h => (h₃ u hu h).trans (le_max_left _ _)
  · exact fun h => (h₁ u hu h).trans (le_max_of_le_right (le_max_left _ _))
  exact fun h => (h₂ u hu h).trans (le_max_of_le_right (le_max_right _ _))

end Run

end ThreeBody.Space
