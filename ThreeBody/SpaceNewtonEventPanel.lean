module

public import ThreeBody.SpaceNewtonEventReport

/-! # Classify a closed panel, including both intervention times. -/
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

def allPairs (f : Pair → Bool) := f .ab && f .bc && f .ac

lemma allPairs_ok {f : Pair → Bool} (hf : allPairs f = true) (i : Pair) : f i = true := by
  simp only [allPairs,Bool.and_eq_true] at hf
  cases i
  · exact hf.1.1
  · exact hf.1.2
  · exact hf.2

def noVisit (g : Panel) := allPairs (fun i => emptyTrack (track g i))

def single (B : Box) (g : Panel) (m : Report) : Bool :=
  m.fit B g && allPairs (fun p => decide (p = m.label) || emptyTrack (track g p))

variable (hg : check L B₀ g = true) (hl : L.Matches M) (H : MaximalFlight M Q V D F)
  (hb : At B₀ D F) (hh : 0 < g.span)

include hg hl H hb hh

theorem missed (he : emptyTrack (track g p) = true)
    (ht : t ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ)) : ¬Visit F p t := by
  obtain ⟨x,hx,rfl⟩ := on_span (g := g) (B₀ := B₀)
    (by rwa [uIcc_of_le (panel_lt _ hh).le])
  have hp : (g.span:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  exact fun h => (tracking hg hl H hb p).none he hx ((visit_iff _ _ _ _ hp).mpr h)

theorem noVisit_ok (he : noVisit g = true)
    (ht : t ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ)) (p : Pair) :
    ¬Visit F p t :=
  missed hg hl H hb hh (allPairs_ok he p) ht

theorem single_ok (he : single B₀ g m = true) :
    Isolated F m B₀.time (g.after B₀).time ∧
    ∀ t ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ), ∀ p, Visit F p t →
      m.label = p ∧ m.Contains F t := by
  obtain ⟨hf,hn⟩ := Bool.and_eq_true _ _ |>.mp he
  have hi := isolate hh (tracking hg hl H hb m.label) hf
  refine ⟨hi, fun t ht p hp => ?_⟩
  have hi₀ := allPairs_ok hn p
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hi₀
  rcases hi₀ with rfl|hw
  · exact ⟨rfl,hi.unique t ht hp⟩
  exact (missed hg hl H hb hh hw ht hp).elim

end Newton

end ThreeBody.Space
