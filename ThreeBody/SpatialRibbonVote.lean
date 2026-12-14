module

public import ThreeBody.SpatialRibbonSeparation

/-! # Choosing a central estimate after deleting missing entries -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

/-- One rank selector for a partial list of labelled measurements.
The candidate at a good diagonal is 2, above every possible answer. -/
def counted (s : Finset Index) (z : Index → ℚ) (i : Index) :=
  s.filter fun j => z j ≤ z i

def choice (s : Finset Index) (z : Index → ℚ) (i : Index) :=
  if i ∈ s ∧ s.card / 2 ≤ (counted s z i).card then z i else 2

def rank (s : Finset Index) (z : Index → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (choice s z)

def vote (s : Finset Index) (z : Index → ℚ) : ℚ :=
  let a := Vector.ofFn fun i => if i ∈ s then z i else 2
  rank s fun i => a[i.val]

def mixed (s : Finset Index) (f : Index → ℚ) :=
  vote s fun i => vote s (two f i)

variable {s g : Finset Index} {z : Index → ℚ}

lemma vote_eq (s : Finset Index) (z : Index → ℚ) : vote s z = rank s z := by
  unfold vote rank
  apply congrArg (fun h : Index → ℚ => Finset.univ.inf' Finset.univ_nonempty h)
  funext i
  simp only [choice,Vector.getElem_ofFn,Fin.eta]
  by_cases hi : i ∈ s
  · have he : counted s (fun j => if j ∈ s then z j else 2) i = counted s z i := by
      ext j
      by_cases hj : j ∈ s <;> simp [counted,hi,hj]
    rw [he]
    simp [hi]
  simp [hi]

theorem lower_vote (hu : x ≤ 2) (hg : g ⊆ s)
    (hs : s.card < g.card + s.card / 2) (h : ∀ i ∈ g, x ≤ (z i:ℝ)) :
    x ≤ (vote s z:ℝ) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (choice s z)
  rw [vote_eq,rank,hi,choice]
  split
  · rename_i ht
    have ha := Finset.card_union_add_card_inter g (counted s z i)
    have hb := Finset.card_le_card (Finset.union_subset hg
      (show counted s z i ⊆ s from Finset.filter_subset _ _))
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (g ∩ counted s z i).card by omega)
    obtain ⟨hg',hk⟩ := Finset.mem_inter.mp hj
    exact (h j hg').trans ((Rat.cast_le (K:=ℝ)).mpr (Finset.mem_filter.mp hk).2)
  simpa using hu

theorem upper_vote (hg : g ⊆ s) (hn : 0 < g.card)
    (hs : s.card / 2 ≤ g.card) (h : ∀ i ∈ g, (z i:ℝ) ≤ y) :
    (vote s z:ℝ) ≤ y := by
  obtain ⟨i,hi,hm⟩ := g.exists_max_image z (Finset.card_pos.mp hn)
  have ht : g ⊆ counted s z i := fun j hj => Finset.mem_filter.mpr ⟨hg hj,hm j hj⟩
  have hh : rank s z ≤ choice s z i := Finset.inf'_le _ (Finset.mem_univ i)
  rw [choice,ite_eq_left ⟨hg hi,hs.trans (Finset.card_le_card ht)⟩] at hh
  rw [vote_eq]
  exact ((Rat.cast_le (K:=ℝ)).mpr hh).trans (h _ hi)

end ThreeBody.Space.Newton.Ribbon.SevenRun
