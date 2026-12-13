module

public import ThreeBody.SpaceNewtonTightFold

/-! # From the whole allowed set of real initial conditions to a physical forecast and event profile. -/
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

variable (H : MaximalFlight M Q V D F) {s₀ s₁ : State}

variable {τ : Fin ms.length → ℝ}

lemma make_windows (hc : Surface.Swept F T ms cuts ws)
    (he : Enumeration F 0 T ms τ) (ha : cuts 0 = 0) (hb : cuts (Fin.last ms.length) = T)
    (hf : Forecast D F B₁ T γ eQ eV) (h : MaximalFlight M Q V D F) :
    Windows F 0 T ms τ (fun i => (cuts i:ℝ)) := by
  refine ⟨he,by simp [ha],by simp [hb],?_,fun j p => (hc.clear j p).le,?_⟩
  · intro p t ht
    exact (flight_distance h (hf.1 t (Icc_subset_uIcc ht)).1 p).continuousWithinAt
  intro i
  have hx := (he.bounds i).1
  obtain ⟨a,b,c,d,e,f⟩ := Surface.arranged_ok hc.ordered i
  exact ⟨((Rat.cast_le (K := ℝ)).mpr (a.trans (b.le.trans c))).trans_lt hx.1,
    hx.2.trans_le ((Rat.cast_le (K := ℝ)).mpr (d.trans (e.le.trans f)))⟩

include hl hn H
theorem result (hb : At B₀ D F)
    (ha : accept L δ B₀ T γ eQ eV ms cuts ws gs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ Surface.Swept F T ms cuts ws ∧
      ∃ τ, Windows F 0 T ms τ (fun i => (cuts i:ℝ)) := by
  obtain ⟨v,hv,hh⟩ := Option.bind_eq_some_iff.mp ha
  unfold finish at hh
  split at hh
  next h =>
    obtain ⟨hz,_,ht,hnil,hleft,hright,hd,htime,hq,hs⟩ := h
    cases hh
    have hp := progress hl hn H (s₀ := start B₀ ms cuts ws) hb hv hnil
    have hsafe : (B₀.time:ℝ) ≠ v.box.time → ∀ t ∈ uIcc (B₀.time:ℝ) (v.box.time:ℝ),
        t ∈ D ∧ Apart (F t) γ := hp.safe
    rw [hz,Rat.cast_zero,htime] at hsafe
    have hfinal := hp.last.close
    rw [Holds,htime] at hfinal
    have hf : Forecast D F v.box T γ eQ eV :=
      ⟨hsafe (Rat.cast_pos.mpr ht).ne,hfinal.1.trans_lt (by exact_mod_cast hq),
        hfinal.2.trans_lt (by exact_mod_cast hs)⟩
    have hsweep : Surface.accept ms cuts ws gs = true := by
      unfold Surface.accept
      have ht' : gs.foldlM Surface.step (Surface.start ms cuts ws) = some v.sweep := hp.sweep
      rw [ht']
      exact hd
    have hcells : Surface.Cells F B₀ gs T := htime ▸ hp.cells
    have hr := Surface.sweep hcells hz hsweep
    have hsum : Census F B₀.time v.box.time ms := hp.census
    rw [hz,Rat.cast_zero,htime] at hsum
    obtain ⟨τ,he⟩ := hsum.enumerate
    exact ⟨hf,hr,τ,make_windows hr he hleft hright hf H⟩
  contradiction

/-- One accepted file works simultaneously for every admissible physical
trajectory in the initial and parameter boxes. -/
theorem physical (hb : At B₀ D F)
    (ha : accept L δ B₀ T γ eQ eV ms cuts ws gs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ (∃ arr τ dep, Surface.Profile F 0 T ms ws arr τ dep) ∧
    (Surface.contacts F 0 T).ncard = 2*ms.length ∧ (Surface.events F 0 T).ncard = 3*ms.length := by
  obtain ⟨hf,hr,τ,hw⟩ := result hl hn H hb ha
  obtain ⟨arr,dep,ht⟩ := hr.times hw
  have hp := Surface.profile hw hr.clear ht
  exact ⟨hf,⟨arr,τ,dep,hp⟩,hp.crossing_count,hp.event_count⟩

end Tight

end Newton

end ThreeBody.Space
