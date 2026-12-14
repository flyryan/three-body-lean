module

public import ThreeBody.SpaceNewtonDecodeEstimate

/-! # Rank selection with ties, a cap and a fixed slot for the diagonal -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

def below (f : Index → ℚ) (i : Index) := Finset.univ.filter fun j => f j ≤ f i
def contender (f : Index → ℚ) (i : Index) : ℚ :=
  if 7 ≤ (below f i).card then f i else 2

/-- Seventh smallest value with a possible upper cap of 2. -/
def seventh (f : Index → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (contender f)

variable {s₀ : Finset Index}

lemma meet (hs : 8 ≤ s₀.card) {s₁ : Finset Index} (ht : 7 ≤ s₁.card) :
    ∃ i ∈ s₀, i ∈ s₁ := by
  have h := Finset.card_union_add_card_inter s₀ s₁
  have hu := (s₀ ∪ s₁).card_le_univ
  rw [Fintype.card_fin] at hu
  have hi : 0 < (s₀ ∩ s₁).card := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hi
  exact ⟨i,Finset.mem_inter.mp hi⟩

theorem lower_seventh (hu : x ≤ 2) (hs : 8 ≤ s₀.card)
    (hh : ∀ j ∈ s₀, x ≤ (f j:ℝ)) : x ≤ (seventh f:ℝ) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α:=Index)) (contender f)
  rw [seventh,hi,contender]
  split
  · rename_i ht
    obtain ⟨j,hj,hj'⟩ := meet hs ht
    exact (hh _ hj).trans ((Rat.cast_le (K:=ℝ)).mpr (Finset.mem_filter.mp hj').2)
  simpa using hu

theorem upper_seventh (hs : 7 ≤ s₀.card)
    (hh : ∀ j ∈ s₀, (f j:ℝ) ≤ y) : (seventh f:ℝ) ≤ y := by
  obtain ⟨i,hi,hmax⟩ := s₀.exists_max_image f (Finset.card_pos.mp (by omega))
  have h : s₀ ⊆ below f i :=
    fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax _ hj⟩
  have hp : seventh f ≤ contender f i :=
    Finset.inf'_le (contender f) (Finset.mem_univ i)
  rw [contender,ite_eq_left (hs.trans (Finset.card_le_card h))] at hp
  exact ((Rat.cast_le (K:=ℝ)).mpr hp).trans (hh _ hi)

/-- Cache the input exactly once per slot before rank selection. -/
def select (f : Index → ℚ) : ℚ :=
  let v := Vector.ofFn f
  seventh fun i => v[i.val]

lemma select_eq (f : Index → ℚ) : select f = seventh f := by
  unfold select
  dsimp only
  congr 1
  funext i
  exact Vector.getElem_ofFn i.isLt

end Ribbon.Recover

end Newton

end ThreeBody.Space
