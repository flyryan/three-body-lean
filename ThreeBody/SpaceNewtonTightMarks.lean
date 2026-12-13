module

public import ThreeBody.SpaceNewtonTightFlight

/-! # A list of tracking bounds suffices for counting the minima. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

variable (hg : Valid L δ B₀ g) (hl : L.Matches M₀) (hn : Nearby L δ M)

variable {p : Pair} {m : Report} {ns : List Report}

theorem missed (hk : Surface.Slice F B₀ g) (hh : 0 < g.span)
    (he : emptyTrack (track g p) = true)
    (ht : t ∈ Icc (B₀.time:ℝ) ((g.after B₀).time:ℝ)) : ¬Visit F p t := by
  obtain ⟨x,hx,rfl⟩ := on_span (g := g) (B₀ := B₀)
    (by rwa [uIcc_of_le (panel_lt _ hh).le])
  obtain ⟨_,_,hc⟩ := hk.curves p
  exact fun h => hc.none he hx ((visit_iff _ _ _ _ (by exact_mod_cast hh.ne')).mpr h)

theorem prepend (hk : Surface.Slice F B₀ g) (hh : 0 < g.span)
    (hs : Scan.consume B₀ g ms = some ns)
    (hc : Census F (g.after B₀).time z ns) : Census F B₀.time z ms := by
  unfold Scan.consume at hs
  split at hs
  next he =>
    cases hs
    exact Census.skip (panel_lt _ hh) hc (fun _ ht i => missed hk hh (allPairs_ok he i) ht)
  cases ms with
  | nil => contradiction
  | cons m ms =>
    change (if single B₀ g m then some ms else none) = some ns at hs
    split at hs
    next he =>
      cases hs
      obtain ⟨hf,hp⟩ := Bool.and_eq_true _ _ |>.mp he
      obtain ⟨_,_,hu⟩ := hk.curves m.label
      have hi := isolate hh hu hf
      apply Census.prepend (panel_lt _ hh) hc hi
      intro t ht p hv
      have ha := allPairs_ok hp p
      simp only [Bool.or_eq_true,decide_eq_true_eq] at ha
      rcases ha with rfl|h
      · exact ⟨rfl,hi.unique t ht hv⟩
      exact (missed hk hh h ht hv).elim
    contradiction

lemma onward {t l r u : ℝ} (hh : ∀ x ∈ uIcc l r, x ∈ D ∧ Apart (F x) d)
    (hr : r ≠ u → ∀ x ∈ uIcc r u, x ∈ D ∧ Apart (F x) d)
    (ht : t ∈ uIcc l u) : t ∈ D ∧ Apart (F t) d := by
  by_cases he : r = u
  · exact hh t (he.symm ▸ ht)
  exact (split_path ht).elim (hh t) (hr he t)

end Tight

end Newton

end ThreeBody.Space
