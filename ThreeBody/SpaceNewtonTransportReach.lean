module

public import ThreeBody.SpaceNewtonTransportEstimate

/-! # Exact endpoint handoff for the perturbed physical trajectory. -/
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

lemma physical_endpoint (hg : Tight.Valid L δ B₀ b.g) (h₀ : Starts b) (hb : At B₀ D F)
    (ha : Legal (proposal L δ b B₀)) :
    let p := proposal L δ b B₀
    let a := b.g.after B₀
    Leftover b (diff B₀ F (parameter M L)) (F a.time - realize a.q)
      (deriv F a.time - realize a.v) (posCost b.g.scale p) (velCost b.g p) := by
  have he := endpoint hl hn hg h₀ (hb.auxiliary hf) (dynamics hf) ha
  have h₁ := inside hf hb.mem
  have h₂ := inside hf (hg.next hl hn hf hb).mem
  dsimp only [diff] at he ⊢
  rwa [h₁.eq_of_nhds,h₁.deriv_eq,h₂.eq_of_nhds,h₂.deriv_eq]

lemma advance_state (hk : 0 < K) (hs : 0 < S)
    (ha : Tracks K S s₀.count s₀.gram s₀.track.box D F (parameter M L))
    (hu : step K S L δ γ s₀ b = some s₁) :
    At s₁.track.box D F ∧ Tracks K S s₁.count s₁.gram s₁.track.box D F (parameter M L) := by
  obtain ⟨ht,hstart,hend,hp,hm,hg⟩ := step_ok hu
  obtain ⟨_,hc,hv,_,_⟩ := Tight.step_ok ht
  have hb : At (s₀.tighter K S).box D F := ha.at_box hk hs
  have hstep := physical_endpoint hl hn hf hc hstart hb hp
  rw [hm,hg,hv]
  have hh := hc.next hl hn hf hb
  refine ⟨hh,hh.mem,hh.ordinary,?_⟩
  exact hstep.next hk hstart hend ha.2.2

end Transport

end Newton

end ThreeBody.Space
