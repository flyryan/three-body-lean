module

public import ThreeBody.SpaceFlyoutCoulombImpactSixLimits

/-! # Eight local readings without labels or a time origin -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}
open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)
variable {R : ℝ → ℝ → Prop}
local notation "rot" => Ejection.Cycle.next

def Augmented (z : Imprint) (b : ℝ) (p : ℝ → ℝ) (t : ℝ) : Prop :=
  z.size=p t ∧ z.expansion=deriv p t/2 ∧
    Sixth t z.residue z.finite z.even z.odd z.stretch b (sensor p)

def Eight (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (z : Imprint) (b : ℝ), Augmented z b p s ∧ Augmented z b q t

lemma Augmented.transport {z : Imprint} (h : Augmented z b p t) (he : p =ᶠ[𝓝 t] q) :
    Augmented z b q t := by
  refine ⟨h.1.trans he.eq_of_nhds,?_,
    h.2.2.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds)⟩
  rw [←he.deriv.eq_of_nhds,h.2.1]

lemma Augmented.seven {z : Imprint} (h : Augmented z b p t) : z.read p t :=
  ⟨h.1,h.2.1,h.2.2.toRefined⟩

lemma Sight.augmented (j : Sight M e D f t d) :
    ∃ z b, Augmented z b (inertiaAt M f) t :=
  ⟨⟨_,_,_,_,_,_,_⟩,_,rfl,rfl,j.six⟩

lemma Site.eight_germ (j : Site M e D f t) (he : inertiaAt M f =ᶠ[𝓝 t] q) :
    Eight (inertiaAt M f) t q t := by
  obtain ⟨d,h⟩ := j.sight
  obtain ⟨z,b,hz⟩ := h.augmented
  exact ⟨z,b,hz,hz.transport he⟩

lemma Eight.seven (h : Eight p s q t) : Matches p s q t := by
  obtain ⟨z,_,hp,hq⟩ := h
  exact ⟨z,hp.seven,hq.seven⟩

lemma Eight.skew (h : Eight (inertiaAt M f) s (inertiaAt N f') t)
    (j : Sight M e D f s d) (k : Sight N e' D' f' t w) :
    imprintSkew M e f s d = imprintSkew N e' f' t w := by
  obtain ⟨z,b,hp,hq⟩ := h
  exact (j.six.unique hp.2.2).2.2.2.2.2.trans (hq.2.2.unique k.six).2.2.2.2.2

def FrequentlyEight (M N : Masses) (f f' : ℝ → Triple3) (I : Set ℝ) (R : ℝ → ℝ → Prop) :=
  ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧ lengthAt f z.1=0 ∧ z.2 ∈ I ∧
    Eight (inertiaAt M f) z.1 (inertiaAt N f') z.2

lemma FrequentlyEight.retain (h : FrequentlyEight M N f f' D' R) :
    Often M N f f' D' (fun s t => R s t ∧ Eight (inertiaAt M f) s (inertiaAt N f') t) :=
  h.mono fun _ ⟨hr,hs,ht,hj⟩ => ⟨⟨hr,hj⟩,hs,ht,hj.seven⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
