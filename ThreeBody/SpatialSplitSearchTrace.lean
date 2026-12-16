module

public import ThreeBody.SpatialSplitSearchAnswer

/-! # A logarithmic list of distinct, physically admissible queries -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

variable {F : ℕ → Bool} {a b : Run}

structure Budget (n : ℕ) (L : List ℕ) : Prop where
  cost : L.length≤2*n.log2+1
  valid : ∀ j ∈ L, 0<j ∧ j≤n/2
  once : L.Nodup

lemma Pair.calls (g : Pair F n a b) : Budget n (combine (pivot n) (F (pivot n)) a b).trace := by
  have hp := pivot_range g.enough
  let p := pivot n
  let L := a.trace.map (fun i => p-1-i)
  let R := b.trace.map (fun i => p+1+i)
  have h₁ (j : ℕ) (hj : j∈L) : 0<j ∧ j<p := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have ht := g.left.inside _ hi
    dsimp [p]
    omega
  have h₂ (j : ℕ) (hj : j∈R) : p<j ∧ j≤n/2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have ht := g.right.inside _ hi
    dsimp [p]
    omega
  have hl : L.Nodup := by
    refine g.left.once.map_on ?_
    intro i hi j hj he
    have hu := g.left.inside _ hi
    have hv := g.left.inside _ hj
    dsimp [p] at he
    omega
  have hr : R.Nodup := g.right.once.map (fun _ _ => Nat.add_left_cancel)
  change Budget n (p::(L++R))
  change 1≤p ∧ p≤n/2 at hp
  constructor
  · simp only [L,R,List.length_cons,List.length_append,List.length_map]
    have hx := g.left.budget
    have hy := g.right.budget
    omega
  · intro j hj
    rw [List.mem_cons,List.mem_append] at hj
    rcases hj with rfl|hj|hj
    · omega
    · have := h₁ _ hj
      omega
    have := h₂ _ hj
    omega
  rw [List.nodup_cons,List.nodup_append']
  refine ⟨?_,hl,hr,?_⟩
  · intro hj
    rcases List.mem_append.mp hj with h|h
    · exact (lt_irrefl _) (h₁ _ h).2
    exact (lt_irrefl _) (h₂ _ h).1
  intro i hi hj
  exact (h₁ _ hi).2.not_ge (h₂ _ hj).1.le

theorem budget (g : Profile F n X) (h : Optimal D X) (hn : 2≤n) (hd : n≤10^60) :
    Budget n (search F n).trace := (runs g h hn hd).calls

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
