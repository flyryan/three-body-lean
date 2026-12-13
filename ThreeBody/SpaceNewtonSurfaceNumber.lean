module

public import ThreeBody.SpaceNewtonSurfaceProfile

/-! # Count the distinct times, independently of event labels and panel boundaries. -/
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

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

variable {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
  {σ₀ σ₁ : State} {k₀ : Query}

variable {arr dep : Fin ms.length → ℝ}

/-- Times of equality of at least one separation with the threshold. -/
def contacts (F : ℝ → Triple3) (s e : ℝ) :=
  {x | x ∈ Icc s e ∧ ∃ q, distance F q x = 3/5}

/-- Threshold contacts together with the strictly subthreshold local minima. -/
def events (F : ℝ → Triple3) (s e : ℝ) :=
  contacts F s e ∪ {x | x ∈ Ioo s e ∧ ∃ q, Visit F q x}

variable (hp : Profile F s e ms ws arr τ dep)
include hp

lemma Profile.middle (i : Fin ms.length) : arr i < τ i ∧ τ i < dep i :=
  ⟨(hp.times i).2.1,(hp.times i).2.2.1⟩

lemma Profile.span (i : Fin ms.length) : arr i < dep i :=
  (hp.middle i).1.trans (hp.middle i).2

lemma Profile.disjoint {f g : Fin ms.length → ℝ}
    (h : ∀ i, arr i ≤ f i ∧ f i < g i ∧ g i ≤ dep i) :
    Disjoint (range f) (range g) := by
  apply disjoint_range_iff.mpr
  intro i j
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact ((h i).2.1.trans_le ((h i).2.2.trans
      ((hp.apart i j h').le.trans ((h j).1.trans (h j).2.1.le)))).ne
  · exact (h i).2.1.ne
  exact (((h j).2.2.trans_lt (hp.apart j i h')).trans_le (h i).1).ne'

lemma Profile.contacts :
    Surface.contacts F s e = range arr ∪ range dep := by
  ext x
  constructor
  · rintro ⟨hx,q,hq⟩
    obtain ⟨i,_,h|h⟩ := (hp.equal x hx q).mp hq
    · exact Or.inl ⟨i,h.symm⟩
    exact Or.inr ⟨i,h.symm⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · have hx := Icc_subset_Icc (hp.times i).1.le (hp.times i).2.2.2.le
      (left_mem_Icc.mpr (hp.span i).le)
    exact ⟨hx,_,(hp.equal _ hx _).mpr ⟨i,rfl,Or.inl rfl⟩⟩
  have hx := Icc_subset_Icc (hp.times i).1.le (hp.times i).2.2.2.le
    (right_mem_Icc.mpr (hp.span i).le)
  exact ⟨hx,_,(hp.equal _ hx _).mpr ⟨i,rfl,Or.inr rfl⟩⟩

theorem Profile.crossing_count : (Surface.contacts F s e).ncard = 2*ms.length := by
  have ha : StrictMono arr := fun i j h => (hp.span i).trans (hp.apart i j h)
  have hb : StrictMono dep := fun i j h => (hp.apart i j h).trans (hp.span j)
  have hd : Disjoint (range arr) (range dep) :=
    hp.disjoint fun i => ⟨le_rfl,hp.span i,le_rfl⟩
  rw [hp.contacts,ncard_union_eq hd,ncard_range_of_injective ha.injective,
    ncard_range_of_injective hb.injective]
  simp [two_mul]

theorem Profile.event_count : (events F s e).ncard = 3*ms.length := by
  have hu : {x | x ∈ Ioo s e ∧ ∃ q, Visit F q x} = range τ := by
    ext x
    constructor
    · rintro ⟨hx,q,h⟩
      obtain ⟨i,_,he⟩ := (hp.exact_iff q x).mp ⟨hx,h⟩
      exact ⟨i,he⟩
    rintro ⟨i,rfl⟩
    obtain ⟨hx,h⟩ := (hp.exact_iff _ _).mpr ⟨i,rfl,rfl⟩
    exact ⟨hx,_,h⟩
  have hd : Disjoint (Surface.contacts F s e) (range τ) := by
    rw [hp.contacts,disjoint_union_left]
    exact ⟨hp.disjoint (fun i => ⟨le_rfl,(hp.middle i).1,(hp.middle i).2.le⟩),
      (hp.disjoint (fun i => ⟨(hp.middle i).1.le,(hp.middle i).2,le_rfl⟩)).symm⟩
  have hf : (Surface.contacts F s e).Finite := by
    rw [hp.contacts]
    exact (finite_range _).union (finite_range _)
  rw [events,hu,ncard_union_eq hd hf,hp.crossing_count,ncard_range_of_injective hp.strict.injective]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

end Surface

end Newton

end ThreeBody.Space
