module

public import ThreeBody.SpaceFlyoutCoulombImpactSingle

/-! # Two collision sizes determine energy and angular momentum without either as input -/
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
/-- No assumption about repetition of a labelled pair. -/
theorem two (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D)
    (hd : inertiaAt M f s ≠ inertiaAt M f t) :
    Read M (inertiaAt M f) s a e ι ∧ Read M (inertiaAt M f) t b e ι ↔
    Excluded M f s a ∧ Excluded M f t b ∧ e=M.energyOf Q V ∧ ι=spinSquare M Q V := by
  constructor
  · rintro ⟨g,j⟩
    obtain ⟨_,ha⟩ := (hit_iff (M:=M)).mp (g.not_regular H.flight hs)
    obtain ⟨_,hb⟩ := (hit_iff (M:=M)).mp (j.not_regular H.flight ht)
    obtain ⟨rfl,hg⟩ := g.compare (record H hs ha)
    obtain ⟨rfl,hj⟩ := j.compare (record H ht hb)
    have he : e = M.energyOf Q V := by
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
      linarith only [hg,hj]
    rw [he] at hg
    exact ⟨ha,hb,he,add_left_cancel hg⟩
  rintro ⟨ha,hb,rfl,rfl⟩
  exact ⟨record H hs ha,record H ht hb⟩

theorem two_germs (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D)
    (hd : p s ≠ p t) (hp : p =ᶠ[𝓝 s] inertiaAt M f) (hq : p =ᶠ[𝓝 t] inertiaAt M f) :
    Read M p s a e ι ∧ Read M p t b e ι ↔
    Excluded M f s a ∧ Excluded M f t b ∧ e=M.energyOf Q V ∧ ι=spinSquare M Q V := by
  rw [hp.eq_of_nhds,hq.eq_of_nhds] at hd
  rw [←two H hs ht hd]
  exact and_congr ⟨fun j => j.transport hp,fun j => j.transport hp.symm⟩
    ⟨fun j => j.transport hq,fun j => j.transport hq.symm⟩

theorem two_flights (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (hs : s ∈ D) (ht : t ∈ D) (hs' : s ∈ D') (ht' : t ∈ D')
    (ha : Excluded M f s a) (hb : Excluded M f t b) (hd : inertiaAt M f s ≠ inertiaAt M f t)
    (hp : inertiaAt M f =ᶠ[𝓝 s] inertiaAt M f') (hq : inertiaAt M f =ᶠ[𝓝 t] inertiaAt M f') :
    Excluded M f' s a ∧ Excluded M f' t b ∧ M.energyOf Q V=M.energyOf Q' V' ∧
    spinSquare M Q V=spinSquare M Q' V' :=
  (two_germs H' hs' ht' hd hp hq).mp ⟨record H hs ha,record H ht hb⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
