module

public import ThreeBody.SpaceNewtonSurfaceLocal

/-! # An accepted sweep certifies transversality everywhere and answers all requests. -/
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

def Query.Holds (k : Query) (F : ℝ → Triple3) : Prop :=
  match k.kind with
  | none => Clear F k.time
  | some (p,flag) => Side flag (distance F p k.time)

lemma Slice.seen (hc : Slice F B₀ g) (hh : 0 < g.span)
    (he : see B₀.time g k₀ = true) : k₀.Holds F := by
  simp only [see,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ha,hb⟩,ht⟩ := he
  have hx : (unitTime B₀ g k₀.time:ℝ) ∈ Icc (0:ℝ) 1 := by
    have h0 : 0 ≤ (k₀.time-B₀.time)/g.span := div_nonneg (sub_nonneg.mpr ha) hh.le
    have h1 : (k₀.time-B₀.time)/g.span ≤ 1 := (div_le_one hh).mpr (by linarith)
    unfold unitTime
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have heq := unitTime_eq B₀ k₀.time hh
  unfold Query.Holds
  cases e : k₀.kind with
  | none =>
    rw [e] at ht
    have hu := (Rat.cast_lt (K := ℝ)).mpr
      (show 3/5 < g.gap from of_decide_eq_true ht)
    push_cast at hu
    rw [←heq]
    exact clear_gap (hc.gaps _ hx) hu
  | some z =>
    obtain ⟨i,flag⟩ := z
    rw [e] at ht
    obtain ⟨_,_,hp⟩ := hc.curves i
    have hs := test_ok hp hx (flag := flag) ht
    unfold approach at hs
    rw [heq] at hs
    exact hs

/-- Only pointwise distance and pair-curve bounds are needed here. -/
def Cells (F : ℝ → Triple3) : Box → List Panel → ℚ → Prop
  | b, [], T => b.time = T
  | b, g::gs, T => Slice F b g ∧ Cells F (g.after b) gs T

theorem cells_of_walk (hl : L.Matches M) (H : MaximalFlight M Q V D F) (hb : At B₀ D F)
    (hw : walk L B₀ gs = some B₁) : Cells F B₀ gs B₁.time := by
  induction gs generalizing B₀ with
  | nil =>
    simp only [walk,Option.some.injEq] at hw
    rw [Cells,hw]
  | cons g gs ih =>
    obtain ⟨hg,hw⟩ := walk_cons hw
    rw [Cells]
    exact ⟨slice_of_check hg hl H hb,ih (at_next hl H hb hg) hw⟩

theorem fold_ok (hc : Cells F B₀ gs T)
    (ha : σ₀.time = B₀.time) (hs : gs.foldlM step σ₀ = some σ₁)
    (hp : σ₁.pending = []) :
    (∀ k ∈ σ₀.pending, Query.Holds k F) ∧
    ∀ x ∈ Ico (B₀.time:ℝ) (T:ℝ), ∀ p, Regular (distance F p) x := by
  induction gs generalizing σ₀ B₀ with
  | nil =>
    change some σ₀ = some σ₁ at hs
    rw [Cells] at hc
    rw [Option.some.inj hs,hp,hc]
    simp
  | cons g gs ih =>
    rw [Cells] at hc
    rw [List.foldlM_cons,step,ha] at hs
    split at hs
    next hh =>
      have h := ih hc.2 (σ₀ := ⟨B₀.time+g.span,σ₀.pending.filter
        (fun k => !see B₀.time g k)⟩) rfl hs
      constructor
      · intro k hk
        by_cases he : see B₀.time g k = true
        · exact hc.1.seen hh.1 he
        exact h.1 k (List.mem_filter.mpr ⟨hk,by simp [he]⟩)
      · intro x hx i
        by_cases hn : x ≤ ((g.after B₀).time:ℝ)
        · exact hc.1.regular hh.1 hh.2 ⟨hx.1,hn⟩ i
        exact h.2 x ⟨(not_le.mp hn).le,hx.2⟩ i
    contradiction

end Surface

end Newton

end ThreeBody.Space
