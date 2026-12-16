module

public import ThreeBody.SpaceFlyoutCoulombImpactSwap

/-! # Resolving all but a genuinely asymmetric reversal -/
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

def Linked (M : Masses) (D D' : Set ℝ) (f f' : ℝ → Triple3) (s t : ℝ) : Prop :=
  ∃ O : E ≃ₗᵢ[ℝ] E, Concurrent M D D' (rotated O f) f' s t

def Resolved (M : Masses) (D D' : Set ℝ) (f f' : ℝ → Triple3) (s t : ℝ) : Prop :=
  Linked M D D' f f' s t ∨ (M.m₂=M.m₃ ∧ Linked M D D' f (swap f') s t)

lemma Linked.history (h : Linked M D D' f f' s s) : History M D D' f f' := by
  obtain ⟨O,hO⟩ := h
  exact Concurrent.history (O:=O) hO

lemma Sight.swapped (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (H : Complete M e D f) (H' : Complete M e D' f')
    (hp : Picture M f f' s t d (-w)) (hm : M.m₂=M.m₃) :
    Linked M D D' f (swap f') s t := by
  have hk := k.swap_inner
  have hc := H'.swap_inner
  have hj := swap_jacobi M f'
  rw [symmetric_eq hm] at hk hc hj
  apply j.concurrent hk H hc
  rw [Picture,hj]
  exact hp

lemma Joint.inspect (h : Joint M M f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f') (ho : Outcome D f) :
    ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧ lengthAt f z.1=0 ∧
      (Resolved M D D' f f' z.1 z.2 ∨
        (M.m₂ ≠ M.m₃ ∧ Matches (inertiaAt M f) z.1 (inertiaAt M f') z.2 ∧
          ∃ d w, Sight M (M.energyOf Q V) D f z.1 d ∧
            Sight M (M.energyOf Q V) D' f' z.2 w ∧ Crossed M f f' z.1 z.2 d w)) := by
  obtain ⟨he,hs,ho'⟩ := h.fate H H' ho
  have ha := h.sites H H' ho (r:=1) ⟨one_pos,by simp⟩
  apply (ha.and_eventually ((first_time.eventually (eventual_bearing H ho h.left)).and
    (second_time.eventually (eventual_bearing H' ho' h.right)))).mono
  rintro z ⟨⟨hr,hh,_,d,w,j,k,_,hc⟩,hj,hk⟩
  have hq := j.outer_gram k.toSite H H' hh hs
  have h₁ := Bearing.analyze j k (hj j) (hk k) hq hc
  have h₂ := complete H'
  rw [he] at k h₂
  refine ⟨hr,j.zero,?_⟩
  rcases h₁ with h₁|⟨h₁,h₃⟩
  · exact Or.inl (Or.inl (j.concurrent k (complete H) h₂ h₁))
  by_cases hm : M.m₂=M.m₃
  · exact Or.inl (Or.inr ⟨hm,j.swapped k (complete H) h₂ h₃ hm⟩)
  exact Or.inr ⟨hm,hh,d,w,j,k,h₁⟩

theorem Joint.symmetric (h : Joint M M f f' D' R) (H : MaximalFlight M Q V D f)
    (H' : MaximalFlight M Q' V' D' f') (ho : Outcome D f) (hm : M.m₂=M.m₃) :
    ∃ᶠ z : ℝ × ℝ in atTop, R z.1 z.2 ∧ Resolved M D D' f f' z.1 z.2 := by
  apply (h.inspect H H' ho).mono
  rintro z ⟨hr,_,hq⟩
  exact ⟨hr,hq.resolve_right fun hh => hh.1 hm⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
