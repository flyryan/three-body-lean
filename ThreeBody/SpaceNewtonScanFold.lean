module

public import ThreeBody.SpaceNewtonScanStep

/-! # Correctness of every successful streaming fold. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Scan
open Enclosures (Problem)

variable {P₀ : Problem} {h₀ : P₀.Valid} {L : Law} {γ T eQ eV : ℚ} {g : Panel}
  {b B₁ : Box} {gs : List Panel} {ms ns : List Report} {r : ℚ}
  {cuts : Fin (ms.length+1) → ℚ}

variable {σ₀ σ₁ σ₂ : State}

/-- No report or separator remains unprocessed at the far end. -/
structure Done (L : Law) (γ : ℚ) (s : State) (gs : List Panel) (b : Box) : Prop where
  panel : Swift.walk L s.box gs = some b
  pass : count s.box gs s.pending = true
  safe : ∀ r ∈ s.times, gate r s.box.time gs = true
  gap : ∀ g ∈ gs, γ ≤ g.gap

lemma gate_step (h : ∀ r ∈ σ₀.times.filter (fun r => !skip σ₀.box.time g r),
    gate r (g.after σ₀.box).time gs = true) :
    ∀ r ∈ σ₀.times, gate r σ₀.box.time (g::gs) = true := by
  intro r hr
  rw [gate]
  split
  · rfl
  next hn =>
    exact h r (List.mem_filter.mpr ⟨hr,by simp [skip,hn]⟩)

lemma step_ok (hs : step L γ σ₀ g = some σ₁) (h : Done L γ σ₁ gs b) :
    Done L γ σ₀ (g::gs) b := by
  unfold step at hs
  split at hs
  next hh =>
    obtain ⟨hh,hd,hc⟩ := hh
    obtain ⟨ms,hn,he⟩ := Option.bind_eq_some_iff.mp hs
    cases he
    refine ⟨?_,consume_ok hh hn h.pass,gate_step h.safe,?_⟩
    · rw [Swift.walk,ite_eq_left hc]
      exact h.panel
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hd
    exact h.gap k hk
  contradiction

theorem fold_ok (hs : gs.foldlM (step L γ) σ₀ = some σ₁)
    (hm : σ₁.pending = []) (hg : σ₁.times = []) : Done L γ σ₀ gs σ₁.box := by
  induction gs generalizing σ₀ with
  | nil =>
    simp only [List.foldlM_nil,Option.pure_def,Option.some.injEq] at hs
    subst σ₀
    exact ⟨rfl,by simp [count,hm],by simp [hg],by simp⟩
  | cons g gs ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨st,ht,hr⟩ := Option.bind_eq_some_iff.mp hs
    exact step_ok ht (ih hr)

end Scan

end Newton

end ThreeBody.Space
