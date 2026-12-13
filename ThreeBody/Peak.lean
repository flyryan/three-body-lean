module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Counting the roots of a strictly concave height profile

For the first return after alignment the two sides of the turning point
must be counted separately, but the turn itself must be counted only once.
Everything here concerns real functions, with no dynamical assumptions.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

def level (f : ℝ → ℝ) (l r y : ℝ) := {x | x ∈ Icc l r ∧ f x = y}

structure Peak (f : ℝ → ℝ) (l p r : ℝ) : Prop where
  inside : p ∈ Ioo l r
  cont : ContinuousOn f (Icc l r)
  rise : StrictMonoOn f (Icc l p)
  fall : StrictAntiOn f (Icc p r)

variable {f g : ℝ → ℝ} {l p r y : ℝ}

/-- The derivative signs and negative curvature imply a unique interior turn.
Only continuity up to the two ends is needed for the derivatives. -/
theorem of_curvature (ord : l < r) (fc : ContinuousOn f (Icc l r))
    (gc : ContinuousOn g (Icc l r))
    (df : ∀ x ∈ Ioo l r, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Ioo l r, deriv g x < 0)
    (left : 0 < g l) (right : g r < 0) :
    ∃ p, Peak f l p r ∧ g p = 0 := by
  have anti : StrictAntiOn g (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) gc
    rwa [interior_Icc]
  obtain ⟨p, hp, hz⟩ := intermediate_value_Ioo' ord.le gc
    (show (0:ℝ) ∈ Ioo _ _ from ⟨right,left⟩)
  have hp' : p ∈ Icc l r := Ioo_subset_Icc_self hp
  refine ⟨p, ⟨hp, fc, ?_, ?_⟩, hz⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fc.mono (Icc_subset_Icc_right hp.2.le))
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo l r := ⟨ht.1,ht.2.trans hp.2⟩
    rw [(df _ ht').deriv, ← hz]
    exact anti (Ioo_subset_Icc_self ht') hp' ht.2
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fc.mono (Icc_subset_Icc_left hp.1.le))
  rw [interior_Icc]
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hp.1.trans ht.1, ht.2⟩
  rw [(df _ ht').deriv, ← hz]
  exact anti hp' (Ioo_subset_Icc_self ht') ht.1

namespace Peak
variable (H : Peak f l p r)
include H

theorem dominates {x : ℝ} (hx : x ∈ Icc l r) (hxp : x ≠ p) : f x < f p := by
  rcases lt_or_gt_of_ne hxp with h|h
  · exact H.rise ⟨hx.1,h.le⟩ (right_mem_Icc.mpr H.inside.1.le) h
  exact H.fall (left_mem_Icc.mpr H.inside.2.le) ⟨h.le,hx.2⟩ h

theorem maximum {x : ℝ} (hx : x ∈ Icc l r) : f x ≤ f p := by
  by_cases h : x = p
  · rw [h]
  exact (H.dominates hx h).le

theorem two (hl : f l < y) (hr : f r < y) (hy : y < f p) :
    ∃ u ∈ Ioo l p, ∃ v ∈ Ioo p r, level f l r y = {u,v} := by
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo H.inside.1.le
    (H.cont.mono (Icc_subset_Icc_right H.inside.2.le))
    (show y ∈ Ioo _ _ from ⟨hl,hy⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' H.inside.2.le
    (H.cont.mono (Icc_subset_Icc_left H.inside.1.le))
    (show y ∈ Ioo _ _ from ⟨hr,hy⟩)
  refine ⟨u,hu,v,hv,?_⟩
  ext x
  simp only [level,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hx,hfx⟩
    rcases le_total x p with he|he
    · exact Or.inl (H.rise.injOn ⟨hx.1,he⟩ (Ioo_subset_Icc_self hu) (hfx.trans eu.symm))
    exact Or.inr (H.fall.injOn ⟨he,hx.2⟩ (Ioo_subset_Icc_self hv) (hfx.trans ev.symm))
  rintro (rfl|rfl)
  · exact ⟨⟨hu.1.le, (hu.2.trans H.inside.2).le⟩,eu⟩
  exact ⟨⟨(H.inside.1.trans hv.1).le,hv.2.le⟩,ev⟩

theorem one : level f l r (f p) = {p} := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact mem_singleton_iff.mpr (by_contra fun h => (H.dominates hx h).ne he)
  rintro (rfl : x = p)
  exact ⟨Ioo_subset_Icc_self H.inside,rfl⟩

theorem none (hy : f p < y) : level f l r y = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx,he⟩
  exact (H.maximum hx).not_gt (hy.trans_eq he.symm)

theorem count (hl : f l < y) (hr : f r < y) :
    (level f l r y).Finite ∧
    (level f l r y).ncard = if y < f p then 2 else if y = f p then 1 else 0 := by
  rcases lt_trichotomy y (f p) with hy|hy|hy
  · obtain ⟨u,hu,v,hv,eq⟩ := H.two hl hr hy
    rw [eq, ite_eq_left hy, ncard_pair (hu.2.trans hv.1).ne]
    exact ⟨(finite_singleton v).insert u,rfl⟩
  · rw [hy, H.one, ncard_singleton, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact ⟨finite_singleton _,rfl⟩
  rw [H.none hy, ite_eq_right hy.not_gt, ite_eq_right hy.ne', ncard_empty]
  exact ⟨finite_empty,rfl⟩

/-- A three-point test localizes the global maximum, even without sampling it. -/
theorem bracket {a b c : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (hc : c ∈ Icc l r) (hab : a < b) (hbc : b < c)
    (h₁ : f a < f b) (h₂ : f c < f b) : p ∈ Ioo a c := by
  constructor
  · by_contra! h
    exact h₁.not_gt (H.fall ⟨h,ha.2⟩ ⟨h.trans hab.le,hb.2⟩ hab)
  by_contra! h
  exact h₂.not_gt (H.rise ⟨hb.1,hbc.le.trans h⟩ ⟨hc.1,h⟩ hbc)

end Peak
end ThreeBody.Lobe
