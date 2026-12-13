module

public import ThreeBody.SpatialTimingSums

/-! # Counting all threshold crossings in shorter observation windows -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ} {T : ℚ} {K : Finset (Fin ms.length)}

lemma cut_iff (hp : Surface.Profile F s e ms ws arr τ dep)
    (hc : EndsBy ws K T) (i : Fin ms.length) {x : ℝ}
    (hx : x ∈ Icc (arr i) (dep i)) :
    x ≤ (T:ℝ) ↔ i ∈ K := by
  constructor
  · intro h
    by_contra hn
    have ht := (Rat.cast_le (K := ℝ)).mpr ((hc i).2 hn)
    exact ht.not_gt ((hp.entries i).1.trans_le (hx.1.trans h))
  intro hk
  exact hx.2.trans ((hp.exits i).2.le.trans ((Rat.cast_le (K := ℝ)).mpr ((hc i).1 hk)))

theorem contacts_before (hp : Surface.Profile F s e ms ws arr τ dep)
    (ht : (T:ℝ) ≤ e) (hc : EndsBy ws K T) :
    Surface.contacts F s T =
      (arr '' (K:Set (Fin ms.length))) ∪ (dep '' (K:Set (Fin ms.length))) := by
  have hh : Surface.contacts F s T = Surface.contacts F s e ∩ Iic (T:ℝ) := by
    ext x
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans ht⟩,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  rw [hh,hp.contacts]
  ext x
  constructor
  · rintro ⟨(⟨i,rfl⟩|⟨i,rfl⟩),hx⟩
    · exact Or.inl ⟨i,(cut_iff hp hc i (left_mem_Icc.mpr (hp.span i).le)).mp hx,rfl⟩
    exact Or.inr ⟨i,(cut_iff hp hc i (right_mem_Icc.mpr (hp.span i).le)).mp hx,rfl⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨Or.inl ⟨i,rfl⟩,(cut_iff hp hc i (left_mem_Icc.mpr (hp.span i).le)).mpr hi⟩
  exact ⟨Or.inr ⟨i,rfl⟩,(cut_iff hp hc i (right_mem_Icc.mpr (hp.span i).le)).mpr hi⟩

theorem crossing_before (hp : Surface.Profile F s e ms ws arr τ dep)
    (ht : (T:ℝ) ≤ e) (hc : EndsBy ws K T) :
    (Surface.contacts F s T).ncard = 2*K.card := by
  have ha : StrictMono arr := fun i j h => (hp.span i).trans (hp.apart i j h)
  have hb : StrictMono dep := fun i j h => (hp.apart i j h).trans (hp.span j)
  have hd : Disjoint (range arr) (range dep) :=
    hp.disjoint fun i => ⟨le_rfl,hp.span i,le_rfl⟩
  rw [contacts_before hp ht hc,
    ncard_union_eq (hd.mono (image_subset_range _ _) (image_subset_range _ _)),
    ncard_image_of_injective _ ha.injective,ncard_image_of_injective _ hb.injective,
    ncard_coe_finset,two_mul]

end Newton.Extended

end ThreeBody.Space
