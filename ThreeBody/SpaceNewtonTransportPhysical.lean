module

public import ThreeBody.SpaceNewtonTransportChain

/-! # Physical forecasts and complete crossing counts from signed responses. -/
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

variable (hl : L.Matches M₀) (hn : Tight.Nearby L δ M) (flight : MaximalFlight M Q V D F)
include hl hn flight
theorem result (hb : At B₀ D F)
    (ha : accept K S L δ B₀ T γ eQ eV ms cuts ws bs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ Surface.Swept F T ms cuts ws ∧
      ∃ τ, Windows F 0 T ms τ (fun i => (cuts i:ℝ)) := by
  unfold accept at ha
  split at ha
  case isFalse => contradiction
  rename_i ok
  obtain ⟨v,hv,hh⟩ := Option.bind_eq_some_iff.mp ha
  unfold Tight.finish at hh
  split at hh
  next h =>
    obtain ⟨hz,_,ht,hnil,hleft,hright,hd,htime,hq,hs⟩ := h
    cases hh
    have hp := progress hl hn flight ok.1 ok.2 (s₀ := beginState S δ B₀ ms cuts ws) hb (start ok.1 S hb hn) hv hnil
    have hsafe : (B₀.time:ℝ) ≠ v.track.box.time → ∀ t ∈ uIcc (B₀.time:ℝ) (v.track.box.time:ℝ),
        t ∈ D ∧ Apart (F t) γ := hp.safe
    rw [hz,Rat.cast_zero,htime] at hsafe
    have hfinal := hp.last.close
    rw [Holds,htime] at hfinal
    have hf : Forecast D F v.track.box T γ eQ eV :=
      ⟨hsafe (Rat.cast_pos.mpr ht).ne,hfinal.1.trans_lt (by exact_mod_cast hq),
        hfinal.2.trans_lt (by exact_mod_cast hs)⟩
    have hsweep : Surface.accept ms cuts ws (bs.map Bundle.g) = true := by
      unfold Surface.accept
      have ht' : (bs.map Bundle.g).foldlM Surface.step (Surface.start ms cuts ws) = some v.track.sweep := hp.sweep
      rw [ht']
      exact hd
    have hcells : Surface.Cells F B₀ (bs.map Bundle.g) T := htime ▸ hp.cells
    have hr := Surface.sweep hcells hz hsweep
    have hsum : Census F B₀.time v.track.box.time ms := hp.census
    rw [hz,Rat.cast_zero,htime] at hsum
    obtain ⟨τ,he⟩ := hsum.enumerate
    exact ⟨hf,hr,τ,Tight.make_windows hr he hleft hright hf flight⟩
  contradiction

/-- A common sequence of signed response matrices works simultaneously for every admissible physical
trajectory in the initial and parameter boxes. -/
theorem physical (hb : At B₀ D F)
    (ha : accept K S L δ B₀ T γ eQ eV ms cuts ws bs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ (∃ arr τ dep, Surface.Profile F 0 T ms ws arr τ dep) ∧
    (Surface.contacts F 0 T).ncard = 2*ms.length ∧ (Surface.events F 0 T).ncard = 3*ms.length := by
  obtain ⟨hf,hr,τ,hw⟩ := result hl hn flight hb ha
  obtain ⟨arr,dep,ht⟩ := hr.times hw
  have hp := Surface.profile hw hr.clear ht
  exact ⟨hf,⟨arr,τ,dep,hp⟩,hp.crossing_count,hp.event_count⟩

end Transport

end Newton

end ThreeBody.Space
