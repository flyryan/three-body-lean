module

public import ThreeBody.SpaceNewtonTransportReach

/-! # Uniform event enumeration and threshold coverage for a list of signed steps. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}
variable {ms : List Report} {cuts : Fin (ms.length+1) → ℚ}
  {ws : Fin ms.length → Surface.Ports} {bs : List Bundle}
variable {s₀ s₁ : State}

variable (hl : L.Matches M₀) (hn : Tight.Nearby L δ M)
    (hf : MaximalFlight M Q V D F)

include hl hn hf

theorem progress (hk : 0 < K) (hs : 0 < S) (ha : At s₀.track.box D F)
    (htr : Tracks K S s₀.count s₀.gram s₀.track.box D F (parameter M L))
    (hh : bs.foldlM (step K S L δ γ) s₀ = some s₁) (he : s₁.track.pending = []) :
    Tight.Progress F D γ s₀.track s₁.track (bs.map Bundle.g) := by
  induction bs generalizing s₀ with
  | nil =>
    change some s₀ = some s₁ at hh
    cases hh
    refine ⟨ha,fun h => (h rfl).elim,?_,?_,rfl⟩
    · rfl
    rw [he]
    exact Census.empty
  | cons b bs ih =>
    rw [List.foldlM_cons] at hh
    obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨hb,htrack⟩ := advance_state hl hn hf hk hs htr hv
    have hr := ih hb htrack hw
    obtain ⟨hmin,hc,hnext,hconsume,hscan⟩ := Tight.step_ok (step_ok hv).1
    have ht := hc.slice hl hn hf (htr.at_box hk hs)
    rw [List.map_cons]
    refine ⟨hr.last,?_,?_,?_,?_⟩
    · intro _ x hx
      apply Tight.onward _ hr.safe hx
      rw [hnext]
      intro y hy
      obtain ⟨u,hu,rfl⟩ := on_span (B₀ := s₀.track.box) (g := b.g) hy
      have hz := hc.here hl hn hf (htr.at_box hk hs) hu
      exact ⟨hz.1,hz.2.1.weaken (by exact_mod_cast hmin)⟩
    · rw [Surface.Cells]
      exact ⟨⟨ht.gaps,ht.curves⟩,hnext ▸ hr.cells⟩
    · have hj := hr.census
      rw [hnext] at hj
      have hz := Tight.prepend ht hc.span hconsume hj
      exact hz
    rw [List.foldlM_cons]
    change Surface.step s₀.track.sweep b.g = some v.track.sweep at hscan
    rw [hscan]
    exact hr.sweep

end Transport

end Newton

end ThreeBody.Space
