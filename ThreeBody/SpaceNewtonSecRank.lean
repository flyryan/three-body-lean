module

public import ThreeBody.SpaceNewtonSecVisit
public import Mathlib.Order.Preorder.Finite

/-! # Matching paired events to the unique chronological listings. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

variable {η T : ℚ} {ws : List Piece} {w₀ : Piece}
  {s₀ s₁ : State} {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
  {τ σ τ' σ' : Fin ts.length → ℝ}

structure Ordered (R : ℕ) (F : ℝ → Triple3) (x s z : ℝ) (ts : List Target)
    (τ : Fin ts.length → ℝ) : Prop where
  strict : StrictMono τ
  inside : ∀ j, τ j ∈ Ioo s z
  correct : ∀ j, (ts.get j).Meets R F x (τ j)

lemma Ordered.same (h : Ordered R F x s z ts τ) (h' : Listing R F x s z ts τ') :
    τ = τ' := by
  choose f _ h₁ using fun i =>
    h'.complete _ (Ioo_subset_Icc_self (h.inside i)) _ (h.correct i).visit
  have hf : StrictMono f := by
    intro i j hij
    apply h'.strict.lt_iff_lt.mp
    rw [h₁,h₁]
    exact h.strict hij
  rw [hf.eq_id] at h₁
  exact (funext h₁).symm

lemma Ordered.skip (h : Ordered R F x t z ts τ) (hh : s < t) :
    Ordered R F x s z ts τ :=
  ⟨h.strict,fun j => ⟨hh.trans (h.inside j).1,(h.inside j).2⟩,h.correct⟩

lemma Ordered.hit (h : Ordered R F x t z ts τ) (ha : t ≤ z)
    (hu : y ∈ Ioo s t) (hv : p₀.Meets R F x y) :
    Ordered R F x s z (p₀::ts) (Fin.cons y τ) := by
  refine ⟨Fin.strictMono_cons.mpr ⟨fun j => hu.2.trans (h.inside j).1,h.strict⟩,?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨hu.1,hu.2.trans_le ha⟩
    rw [Fin.cons_succ]
    exact ⟨hu.1.trans (hu.2.trans (h.inside i).1),(h.inside i).2⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hv
  rw [Fin.cons_succ]
  exact h.correct i

def Docket (R : ℕ) (η : ℚ) (F G : ℝ → Triple3) (x y x₀ y₀ x₁ y₁ : ℝ) (ts : List Target) :=
  x₀ ≤ x₁ ∧ y₀ ≤ y₁ ∧ ∃ τ σ, Ordered R F x x₀ x₁ ts τ ∧ Ordered R G y y₀ y₁ ts σ ∧
    ∀ j, Duo R (ts.get j) η F G x y (τ j) (σ j)

lemma Docket.empty : Docket R η F G x y x₀ y₀ x₀ y₀ [] := by
  refine ⟨le_rfl,le_rfl,fun _ => 0,fun _ => 0,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  all_goals intro i; exact Fin.elim0 i

lemma Docket.skip (h : Docket R η F G x y x₁ y₁ x₂ y₂ ts) (hu : x₀ < x₁) (hv : y₀ < y₁) :
    Docket R η F G x y x₀ y₀ x₂ y₂ ts := by
  obtain ⟨ha,hb,τ,σ,ht,hs,hw⟩ := h
  exact ⟨hu.le.trans ha,hv.le.trans hb,τ,σ,ht.skip hu,hs.skip hv,hw⟩

lemma Docket.hit (h : Docket R η F G x y x₁ y₁ x₂ y₂ ts)
    (hu : t ∈ Ioo x₀ x₁) (hv : s ∈ Ioo y₀ y₁)
    (ht : p₀.Meets R F x t) (hs : p₀.Meets R G y s)
    (he : Duo R p₀ η F G x y t s) : Docket R η F G x y x₀ y₀ x₂ y₂ (p₀::ts) := by
  obtain ⟨ha,hb,τ,σ,hτ,hσ,hw⟩ := h
  refine ⟨(hu.1.trans hu.2).le.trans ha,(hv.1.trans hv.2).le.trans hb,
    Fin.cons t τ,Fin.cons s σ,hτ.hit ha hu ht,hσ.hit hb hv hs,?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact he
  rw [Fin.cons_succ,Fin.cons_succ]
  exact hw i

end Ribbon.Sec

end Newton

end ThreeBody.Space
