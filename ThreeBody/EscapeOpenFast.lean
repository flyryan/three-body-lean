module

public import ThreeBody.EscapeOpenLimits
public import ThreeBody.EscapeOpenPatch

/-! # Relative openness, common clearance and shape patches with positive limiting velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

open Projection

/-- The same initial physical state has all properties, including a common
positive separation and a nonzero limiting third velocity at both ends. -/
theorem open_fast_family (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) (H : LocalFastFamily) : OpenFastFamily M E ε := by
  obtain ⟨d,hd,hangle⟩ := near_circle ε hε
  obtain ⟨p,r,hr,hu,hs,hf,he,hg⟩ := H d hd
  obtain ⟨a,b,k,A⟩ := rescale M he hE
  have hh : ∀ᶠ z in 𝓝 p, Lift.spin z = 0 → Lift.defect z = 1 → FastGood d r z := hg
  have ha : AngularBound d ε := hangle
  have h₀ := fast_give h₂ h₃ hE ha A (hh.self_of_nhds hs hf)
  have hu' : ∀ᶠ P in 𝓝 (point a b p), P ∈ surface M E → FastRealized M E ε (a*r) P := by
    obtain ⟨ht,hx⟩ := decode_near A.length A.speed hu hf
    filter_upwards [hx,ht.eventually hh] with P hi hP hsur
    obtain ⟨h₁,h₂',h₃',he⟩ := back h₂ h₃ A hi hsur
    have B : Scale M (Lift.energy (decode a b P)) E a b k := by rw [h₃']; exact A
    exact he ▸ fast_give h₂ h₃ hE ha B (hP h₁ h₂')
  obtain ⟨O,hO,hop,hm⟩ := mem_nhds_iff.mp hu'
  exact ⟨a*r,mul_pos A.length hr,O,hop,⟨_,hm,h₀.realized.on_surface⟩,fun _ h => hO h.1 h.2⟩

theorem OpenFastFamily.shape_patch (H : OpenFastFamily M E ε) :
    ∃ r > 0, ∃ s : Space3, ‖s‖ = 1 ∧ ∃ ρ > 0, ∀ t : Space3, ‖t‖ = 1 →
      dist t s < ρ → ∃ P : Start, FastRealized M E ε r P ∧ bodyShape P.1 = t := by
  obtain ⟨r,hr,O,ho,⟨P,hp⟩,h⟩ := H
  obtain ⟨_,_,_,_,G,_⟩ := (h P hp).realized
  obtain ⟨ρ,hρ,hb⟩ := ShapePatch.contains_ball G.equal₂ G.equal₃ G.neg ho hp
  refine ⟨r,hr,bodyShape P.1,shape_unit (positive_size hp.2.1),ρ,hρ,?_⟩
  intro t ht hd
  obtain ⟨Q,hQ,hs⟩ := hb t ht hd
  exact ⟨Q,h Q hQ,hs⟩

theorem OpenFastFamily.distinct (H : OpenFastFamily M E ε) :
    ∃ r > 0, ∃ ρ > 0, ∃ f : ℂ → Start, ContinuousAt f 0 ∧
      (∀ c ∈ Metric.ball (0:ℂ) ρ, FastRealized M E ε r (f c)) ∧
      Set.InjOn (fun c => bodyShape (f c).1) (Metric.ball (0:ℂ) ρ) := by
  obtain ⟨r,hr,O,ho,⟨P,hp⟩,h⟩ := H
  obtain ⟨_,_,_,_,G,_⟩ := (h P hp).realized
  obtain ⟨ρ,hρ,f,_,hc,hg,hi⟩ := ShapePatch.distinct G.equal₂ G.equal₃ G.neg ho hp
  exact ⟨r,hr,ρ,hρ,f,hc,fun c hv => h _ (hg c hv),hi⟩

end ThreeBody.Release.Escape
