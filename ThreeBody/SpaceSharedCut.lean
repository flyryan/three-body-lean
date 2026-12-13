module

public import ThreeBody.SpaceSharedCache

/-! # Logarithmic search when the sign at the distinguished index is unreliable -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

/-- Only indices on the grid are constrained. The answer at k is arbitrary. -/
structure Separates (q : ℕ → Bool) (n k : ℕ) : Prop where
  inside : k ≤ n
  before : ∀ i < k, q i = true
  after : ∀ i ≤ n, k < i → q i = false

def depth (n : ℕ) := n.log2 + 1

/-- The second component counts calls to q. -/
def cut (q : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | d+1, lo, hi =>
    let mid := (lo + hi) / 2
    let w := if q mid then cut q d mid hi else cut q d lo mid
    (w.1,w.2+1)

lemma cut_cost (q : ℕ → Bool) (d lo hi : ℕ) : (cut q d lo hi).2 = d := by
  induction d generalizing lo hi with
  | zero => rfl
  | succ d ih =>
    rw [cut]
    dsimp only
    split <;> rw [ih]

lemma Separates.keep {q : ℕ → Bool} {n k : ℕ} (h : Separates q n k)
    (d lo hi : ℕ) (hl : lo ≤ k) (hr : k ≤ hi) (hn : hi ≤ n) (hw : hi-lo ≤ 2^d) :
    (cut q d lo hi).1 ≤ k ∧ k ≤ (cut q d lo hi).1+1 := by
  induction d generalizing lo hi with
  | zero =>
    simp only [cut,pow_zero] at hw ⊢
    omega
  | succ d ih =>
    rw [pow_succ] at hw
    rw [cut]
    dsimp only
    split
    · next hm =>
        have h₁ : (lo+hi)/2 ≤ k := by
          by_contra! hg
          rw [h.after _ (by omega) hg] at hm
          contradiction
        exact ih _ _ h₁ hr hn (by omega)
    · next hm =>
        have h₁ : k ≤ (lo+hi)/2 := by
          by_contra! hg
          exact hm (h.before _ hg)
        exact ih _ _ hl h₁ (by omega) (by omega)

/-- At most two neighboring indices remain, including at either end of the grid. -/
def pair (q : ℕ → Bool) (n : ℕ) : List (Fin (n+1)) × ℕ :=
  let w := cut q (depth n) 0 n
  ([⟨min w.1 n,Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ⟨min (w.1+1) n,Nat.lt_succ_of_le (min_le_right _ _)⟩],w.2)

lemma pair_size (q : ℕ → Bool) (n : ℕ) : (pair q n).1.length = 2 ∧ (pair q n).2 = depth n :=
  ⟨rfl,cut_cost _ _ _ _⟩

theorem Separates.hit {q : ℕ → Bool} {n : ℕ} {k : Fin (n+1)}
    (h : Separates q n k) : k ∈ (pair q n).1 := by
  obtain ⟨hl,hr⟩ := h.keep (depth n) 0 n (Nat.zero_le _) h.inside le_rfl
    ((Nat.sub_zero n).le.trans Nat.lt_log2_self.le)
  rw [pair]
  dsimp only
  simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
  have := h.inside
  omega

end Shared
end Horizon

end ThreeBody.Space
