module

public import ThreeBody.SpatialRibbonVote

/-! # A computable estimate for every correctable pattern of omissions and errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {s g : Finset Index} {z f : Index → ℚ} {d : ℝ} {i : Index}

/-- The value at i may be the diagonal sentinel. The others in the
trusted subset bound the answer on both sides. -/
lemma vote_secure (hl : |l| ≤ 2) (hd : 0 ≤ d) (hg : g ⊆ s) (hi : i ∈ g)
    (hs : s.card < g.card + s.card / 2) (hu : s.card / 2 < g.card)
    (hz : l-d ≤ (z i:ℝ)) (hh : ∀ j ∈ g, j ≠ i → |(z j:ℝ) - l| ≤ d) :
    |(vote s z:ℝ) - l| ≤ d := by
  have ht : l-d ≤ 2 := by linarith only [(abs_le.mp hl).2,hd]
  rw [abs_le,sub_le_iff_le_add]
  constructor
  · have hv := lower_vote (z := z) ht hg hs (by
      intro j hj
      by_cases he : j = i
      · rwa [he]
      linarith only [(abs_le.mp (hh j hj he)).1])
    linarith only [hv]
  have he := Finset.card_erase_of_mem hi
  have hm := Finset.card_le_card hg
  apply upper_vote (g := g.erase i) (Finset.Subset.trans (Finset.erase_subset _ _) hg)
    (by omega) (by omega)
  intro j hj
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
  exact sub_le_iff_le_add.mp (abs_le.mp (hh j hj' hji)).2

variable {r₀ : ℝ} {k : ℕ} {τ : Fin 7 → ℝ}

theorem Record.mixed_bound (h : Record F (l/2) τ) (hl : |l| ≤ 2)
    (hm : 2*k+2 ≤ s.card)
    (hf : Fits s k r₀ (fun j => (f j:ℝ)) (measure F τ)) :
    |(mixed s f:ℝ) - l| ≤ 7/10^19 + 75012000*r₀ := by
  obtain ⟨bad,hb,hf⟩ := hf
  let good := s \ bad
  have hg : good ⊆ s := Finset.sdiff_subset
  have hc : s.card - bad.card ≤ good.card := Finset.le_card_sdiff _ _
  have hs : s.card < good.card + s.card / 2 := by omega
  have hu : s.card / 2 < good.card := by omega
  have hx (i) (hi : i ∈ good) : |(f i:ℝ) - measure F τ i| ≤ r₀ :=
    hf _ (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < good.card by omega)
  have hr := (abs_nonneg _).trans (hx _ hi)
  have hd := error_nonneg hr
  have rowGood (j) (hj : j ∈ good) : |(vote s (two f j):ℝ) - l| ≤ error r₀ := by
    apply vote_secure hl hd hg hj hs hu
    · simp only [two,ite_true,Rat.cast_ofNat]
      linarith only [hd,(abs_le.mp hl).2]
    intro u hgu hne
    exact h.two_readings hl hne.symm (hx _ hj) (hx _ hgu)
  apply vote_secure (d := error r₀) hl hd hg hi hs hu
  · linarith only [(abs_le.mp (rowGood i hi)).1]
  exact fun j hj _ => rowGood j hj

theorem Observed.mixed {u : Index → ℝ} (h : Observed r l u) (hm : 2*k+2 ≤ s.card)
    (hf : Fits s k r₀ (fun j => (f j:ℝ)) u) :
    |(SevenRun.mixed s f:ℝ) - l| ≤ 7/10^19 + 75012000*r₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,rfl⟩ := h.realization
  exact hh.mixed_bound h.limit hm hf

end ThreeBody.Space.Newton.Ribbon.SevenRun
