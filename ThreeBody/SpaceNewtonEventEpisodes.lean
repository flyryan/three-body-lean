module

public import ThreeBody.SpaceNewtonEventWindows

/-! # Connected visits in the union over pairs, counted without multiplicities. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

/-- The intervals during which at least one separation is strictly below
3/5 have one nonempty component per report. Each component uses only
that pair, whose minimum there is strict and unique. -/
structure Episodes (F : ℝ → Triple3) (s e : ℝ) (ms : List Report)
    (τ : Fin ms.length → ℝ) : Prop extends Enumeration F s e ms τ where
  hits : ∀ i, τ i ∈ CloseTimes F s e
  distinct : Function.Injective (fun i => connectedComponentIn (CloseTimes F s e) (τ i))
  all : ∀ x ∈ CloseTimes F s e, ∃ i, connectedComponentIn (CloseTimes F s e) x =
    connectedComponentIn (CloseTimes F s e) (τ i)
  pair : ∀ i, ∀ x ∈ connectedComponentIn (CloseTimes F s e) (τ i), ∀ q,
    distance F q x < 3/5 ↔ q = (ms.get i).label
  minimum : ∀ i, ∀ x ∈ connectedComponentIn (CloseTimes F s e) (τ i), x ≠ τ i →
    distance F (ms.get i).label (τ i) < distance F (ms.get i).label x

theorem Windows.episodes (W₀ : Windows F s z ms τ a) : Episodes F s z ms τ := by
  have hh : ∀ i, τ i ∈ CloseTimes F s z :=
    fun i => close_times_mono (W₀.left i) (W₀.right i) (W₀.pass i).member
  refine ⟨W₀.enumeration,hh,?_,?_,fun i =>
    (W₀.pass i).exclusive (W₀.left i) (W₀.right i),?_⟩
  · intro i j h
    have ht := mem_connectedComponentIn (hh i)
    change connectedComponentIn _ _ = connectedComponentIn _ _ at h
    rw [h,(W₀.pass j).component (W₀.left j) (W₀.right j)] at ht
    exact W₀.same_window (W₀.boxes i) ht.1
  · intro x hx
    obtain ⟨i,hi⟩ := W₀.cover hx
    exact ⟨i,(W₀.pass i).connected (W₀.left i) (W₀.right i) hi⟩
  intro i x hx
  rw [(W₀.pass i).component (W₀.left i) (W₀.right i)] at hx
  exact (W₀.pass i).strict ⟨hx.1.1.le,hx.1.2.le⟩

/-- In particular, the number of distinct components is exactly
the length of the finite report, even for a simultaneous pair search. -/
theorem Episodes.card (he : Episodes F s z ms τ) :
    Set.ncard ((connectedComponentIn (CloseTimes F s z)) '' CloseTimes F s z) =
      ms.length := by
  have eq : connectedComponentIn (CloseTimes F s z) '' CloseTimes F s z =
      Set.range (fun i => connectedComponentIn (CloseTimes F s z) (τ i)) := by
    ext c
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,h⟩ := he.all x hx
      exact ⟨i,h.symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨τ i,he.hits i,rfl⟩
  rw [eq,Set.ncard_range_of_injective he.distinct]
  simp

end Newton

end ThreeBody.Space
