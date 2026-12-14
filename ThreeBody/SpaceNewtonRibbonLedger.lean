module

public import ThreeBody.SpaceNewtonRibbonTrack

/-! # Accumulate the ordered list of all, and only, the predicted minima -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

structure Listing (R : ℕ) (F : ℝ → Triple3) (x s z : ℝ) (ts : List Target)
    (τ : Fin ts.length → ℝ) : Prop where
  strict : StrictMono τ
  inside : ∀ j, τ j ∈ Ioo s z
  correct : ∀ j, (ts.get j).Meets R F x (τ j)
  complete : ∀ t ∈ Icc s z, ∀ i, Visit F i t → ∃ j, (ts.get j).label = i ∧ τ j = t

structure Sweep (C : Setup) (F : ℝ → Triple3) (x s z : ℝ) (ts : List Target) : Prop where
  ordered : s ≤ z
  domain : s < z → ∀ t ∈ Icc s z, Apart (F t) C.away
  enumeration : s < z → ∃ τ, Listing C.size F x s z ts τ
  vanished : s = z → ts = []

variable {τ : Fin ts.length → ℝ}

lemma Listing.exact_iff (he : Listing R F x s z ts τ) (i : Pair) (t : ℝ) :
    (t ∈ Icc s z ∧ Visit F i t) ↔ ∃ j, (ts.get j).label = i ∧ τ j = t := by
  constructor
  · exact fun h => he.complete _ h.1 _ h.2
  rintro ⟨j,rfl,rfl⟩
  exact ⟨Ioo_subset_Icc_self (he.inside j),(he.correct j).visit⟩

lemma Sweep.empty : Sweep C F x s s [] :=
  ⟨le_rfl,fun h => (h.ne rfl).elim,fun h => (h.ne rfl).elim,fun _ => rfl⟩

lemma Sweep.tail (he : Sweep C F x t z ts) :
    ∃ τ : Fin ts.length → ℝ, StrictMono τ ∧ (∀ j, τ j ∈ Ioo t z) ∧
    (∀ j, (ts.get j).Meets C.size F x (τ j)) ∧
    ∀ y ∈ Ioc t z, ∀ i, Visit F i y → ∃ j, (ts.get j).label = i ∧ τ j = y := by
  rcases he.ordered.eq_or_lt with hz|hz
  · obtain rfl := he.vanished hz
    refine ⟨fun _ => 0,?_,?_,?_,?_⟩
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
    · intro y hy
      exact (not_lt_of_ge (hy.2.trans hz.ge) hy.1).elim
  obtain ⟨τ,hτ⟩ := he.enumeration hz
  exact ⟨τ,hτ.strict,hτ.inside,hτ.correct,fun _ hy => hτ.complete _ (Ioc_subset_Icc_self hy)⟩

lemma Sweep.cover (he : Sweep C F x t z ts) (ha : ∀ y ∈ Icc s t, Apart (F y) C.away) :
    ∀ y ∈ Icc s z, Apart (F y) C.away := by
  intro y hy
  rcases le_or_gt y t with hr|hr
  · exact ha _ ⟨hy.1,hr⟩
  exact he.domain (hr.trans_le hy.2) _ ⟨hr.le,hy.2⟩

lemma Sweep.skip (he : Sweep C F x t z ts) (hh : s < t)
    (ha : ∀ y ∈ Icc s t, Apart (F y) C.away) (hn : ∀ y ∈ Icc s t, ∀ i, ¬Visit F i y) :
    Sweep C F x s z ts := by
  have hp := hh.trans_le he.ordered
  refine ⟨hp.le,fun _ => he.cover ha,fun _ => ?_,fun h => (hp.ne h).elim⟩
  obtain ⟨τ,hτ,hi,hc,hv⟩ := he.tail
  refine ⟨τ,hτ,fun j => ⟨hh.trans (hi j).1,(hi j).2⟩,hc,?_⟩
  intro y hy i hw
  rcases le_or_gt y t with hr|hr
  · exact (hn _ ⟨hy.1,hr⟩ _ hw).elim
  exact hv _ ⟨hr,hy.2⟩ _ hw

lemma Sweep.hit (he : Sweep C F x t z ts) (ha : ∀ y ∈ Icc s t, Apart (F y) C.away)
    (hy : y ∈ Ioo s t) (hm : p₀.Meets C.size F x y)
    (hn : ∀ w ∈ Icc s t, ∀ i, Visit F i w → p₀.label = i ∧ y = w) :
    Sweep C F x s z (p₀::ts) := by
  have hp := hy.1.trans (hy.2.trans_le he.ordered)
  refine ⟨hp.le,fun _ => he.cover ha,fun _ => ?_,fun h => (hp.ne h).elim⟩
  obtain ⟨τ,hτ,hi,hc,hv⟩ := he.tail
  refine ⟨Fin.cons y τ,Fin.strictMono_cons.mpr ⟨fun j => hy.2.trans (hi j).1,hτ⟩,?_,?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨hy.1,hy.2.trans_le he.ordered⟩
    rw [Fin.cons_succ]
    exact ⟨hy.1.trans (hy.2.trans (hi i).1),(hi i).2⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hm
    rw [Fin.cons_succ]
    exact hc i
  intro w hw i hvi
  rcases le_or_gt w t with hr|hr
  · exact ⟨0,hn w ⟨hw.1,hr⟩ _ hvi⟩
  obtain ⟨j,hj,heq⟩ := hv w ⟨hr,hw.2⟩ _ hvi
  exact ⟨j.succ,hj,(Fin.cons_succ _ _ j).trans heq⟩

end Ribbon

end Newton

end ThreeBody.Space
