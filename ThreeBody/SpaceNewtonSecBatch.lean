module

public import ThreeBody.SpaceNewtonSecRank

/-! # Transport the coupled estimates through an arbitrary accepted partition. -/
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

variable (hd : x ≠ y)
include hl hn HF HG hx hy hd

theorem batch (hb : Together C.size m b₁ x y F G)
    (hs : ws.foldlM (step C) ⟨b₁,ts⟩ = some s₁) (hf : s₁.todo = [])
    (he : extra C η m b₁ ts ws = true) :
    Docket C.size η F G x y (b₁.time C.size x) (b₁.time C.size y)
      (s₁.base.time C.size x) (s₁.base.time C.size y) ts := by
  induction ws generalizing m b₁ ts with
  | nil =>
    cases Option.some.inj hs
    change ts = [] at hf
    rw [hf]
    exact Docket.empty
  | cons w ws ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨mid,hstep,ht⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨r,ha,ht'⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨rest,hc',he'⟩ := Option.bind_eq_some_iff.mp ht'
    cases Option.some.inj he'
    have hg := purchase_ok ha
    obtain ⟨hc,hz,hnxt⟩ := extra_next he ha
    have h₀ := advance hg hc hl hn HF HG hx hy hb hd
    change consume C b₁ w r ts = some rest at hc'
    unfold consume at hc'
    split at hc'
    · rename_i hw
      rw [ite_eq_left hw] at hnxt
      cases ts with
      | nil => contradiction
      | cons p ps =>
        simp only [List.tail_cons] at hnxt
        change (if confirmed C b₁ w.panel r p then some ps else none) = some rest at hc'
        split at hc'
        · rename_i hj
          cases Option.some.inj hc'
          obtain ⟨t,hu,s,hv,h₁,h₂,h₃⟩ :=
            paired hg hc hl hn HF HG hx hy hb hd (hz hw p _ rfl) hj
          exact (ih h₀ ht hnxt).hit hu hv h₁ h₂ h₃
        contradiction
    · rename_i hw
      rw [ite_eq_right hw] at hnxt
      split at hc'
      · cases Option.some.inj hc'
        refine (ih h₀ ht hnxt).skip ?_ ?_
        · rw [time_advance]
          exact lt_add_of_pos_right _ (hg.fence.span_pos hx)
        rw [time_advance]
        exact lt_add_of_pos_right _ (hg.fence.span_pos hy)
      contradiction

theorem accepted (hb : Together C.size 0 b₁ x y F G)
    (hs : accepts C b₁ ts T ws = true) (he : extra C η 0 b₁ ts ws = true) :
    Docket C.size η F G x y 0 0 T T ts := by
  unfold accepts at hs
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hu
  obtain ⟨hr,_,_⟩ := of_decide_eq_true h₁
  split at hv
  · contradiction
  rename_i u hz
  obtain ⟨ht,hu'⟩ := Bool.and_eq_true_iff.mp hv
  have hk := batch hl hn HF HG hx hy hd hb hz (List.isEmpty_iff.mp ht) he
  rwa [atClock_ok hr h₂ hx,atClock_ok hr h₂ hy,Rat.cast_zero,
    atClock_ok hr hu' hx,atClock_ok hr hu' hy] at hk

end Ribbon.Sec

end Newton

end ThreeBody.Space
