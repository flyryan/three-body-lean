module

public import ThreeBody.FlyLimit
public import ThreeBody.EscapeOpenFast

/-! # One neighborhood supplies the same floor and two positive escape speeds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

theorem Voyage.full (H : Voyage d z) (hc : ∀ t, r ≤ clearance (z t)) :
    Projection.FastGood d r (z 0) := by
  obtain ⟨σ,h₀,hm,hs,hσ⟩ := H.clock
  have J := H.physical_vectors h₀ hm hs hσ
  refine ⟨_,_,_,_,J,by rw [h₀],by rw [h₀],by rw [h₀],by rw [h₀],?_,?_,?_⟩
  · intro t
    rw [base_norm]
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hc (σ t))
    exact ⟨h₁,le_min_iff.mp h₂⟩
  · obtain ⟨V,hV,h⟩ := H.front.limit
    have ht := hm.monotone.tendsto_atTop_atTop fun a => by
      obtain ⟨b,hb⟩ := hs a
      exact ⟨b,hb.ge⟩
    exact ⟨V,hV,h.comp ht⟩
  obtain ⟨W,hW,h⟩ := H.incoming
  have ht := hm.monotone.tendsto_atBot_atBot fun a => by
    obtain ⟨b,hb⟩ := hs a
    exact ⟨b,hb.le⟩
  exact ⟨W,hW,h.comp ht⟩

theorem neighborhoods : LocalFastFamily := by
  intro d hd
  obtain ⟨p,r,hr,hp,hf,he,H⟩ := open_voyages hd
  refine ⟨p,r,hr,hp,hf.spin_zero,hf.defect_one,he,?_⟩
  filter_upwards [H] with q hq hs hl
  obtain ⟨z,rfl,hz,hc⟩ := hq ⟨hl,hs⟩
  exact hz.full hc

theorem clearance_neighborhoods : LocalFamily := by
  intro d hd
  obtain ⟨p,r,hr,hp,hf,he,H⟩ := open_voyages hd
  refine ⟨p,r,hr,hp,hf.spin_zero,hf.defect_one,he,?_⟩
  filter_upwards [H] with q hq hs hl
  obtain ⟨z,rfl,hz,hc⟩ := hq ⟨hl,hs⟩
  obtain ⟨x,u,y,v,J,h₁,h₂,h₃,h₄,h₅,_⟩ := hz.full hc
  exact ⟨x,u,y,v,J,h₁,h₂,h₃,h₄,h₅⟩

end ThreeBody.Release.Escape.Lift
