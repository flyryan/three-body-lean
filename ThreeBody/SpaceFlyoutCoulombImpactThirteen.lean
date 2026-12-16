module

public import ThreeBody.SpaceFlyoutCoulombImpactJetRecover

/-! # The nine readings are precisely the record through order thirteen -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
lemma Jet.inclined {A B : Imprint} {r₁ r₂ v₁ v₂ : ℝ}
    (h : Jet 13 p s q t) (j : RecordAt p s) (k : RecordAt q t)
    (hp : Inclination A r₁ v₁ p s) (hq : Inclination B r₂ v₂ q t)
    (ha : 0<A.residue) : A=B ∧ r₁=r₂ ∧ v₁=v₂ := by
  have hh := (h.mono (by decide : 4≤13)).pulse j k ⟨ha,hp.2.2.residue⟩
  have he := tendsto_nhds_unique hh.2 hq.2.2.residue
  obtain ⟨x,hx,he'⟩ := positive_cube ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Compare.recover hp hq he he' hx.ne'
    (Jet.read (n:=9) j k h)
  refine ⟨?_,h₅,h₆⟩
  have hs := hp.1.trans (h.size.trans hq.1.symm)
  have hr := hp.2.1.trans ((Jet.rate (n:=9) j k h).trans hq.2.1.symm)
  cases A
  cases B
  congr

theorem Jet.nine (h : Jet 13 (inertiaAt M f) s (inertiaAt N f') t)
    (j : RecordAt (inertiaAt M f) s) (k : RecordAt (inertiaAt N f') t)
    (hj : Site M e D f s) (hk : Site N e' D' f' t) :
    Nine (inertiaAt M f) s (inertiaAt N f') t := by
  obtain ⟨d,h₁⟩ := hj.sight
  obtain ⟨w,h₂⟩ := hk.sight
  obtain ⟨A,b,v,hp⟩ := h₁.inclination
  obtain ⟨B,c,r,hq⟩ := h₂.inclination
  have ha := (h₁.seven_limits.unique hp.2.2).1
  obtain ⟨rfl,rfl,rfl⟩ := h.inclined j k hp hq (ha ▸ sig_pos M)
  exact ⟨A,b,v,hp,hq⟩

theorem Nine.jet (h : Nine p s q t)
    (j : RecordAt p s) (k : RecordAt q t) (hp : Pulse p s η) :
    Jet 13 p s q t := by
  obtain ⟨A,b,v,h₁,h₂⟩ := h
  have he := tendsto_nhds_unique hp.2 h₁.2.2.residue
  obtain ⟨x,hx,hx'⟩ := positive_cube (he ▸ hp.1 : 0<A.residue)
  have hi := Compare.same h₁ h₂ hx' hx.ne'
  rw [sub_self,zero_div] at hi
  exact (jet_iff_read (n:=9) j k).mpr
    ⟨h₁.1.symm.trans h₂.1,h₁.2.1.symm.trans h₂.2.1,hi⟩

/-- The nine measurements exhaust the observation through degree thirteen. -/
theorem thirteen (j : RecordAt (inertiaAt M f) s) (k : RecordAt (inertiaAt N f') t)
    (hj : Site M e D f s) (hk : Site N e' D' f' t) :
    Jet 13 (inertiaAt M f) s (inertiaAt N f') t ↔
    Nine (inertiaAt M f) s (inertiaAt N f') t :=
  ⟨fun h => h.nine j k hj hk,fun h => h.jet j k hj.pulse⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
