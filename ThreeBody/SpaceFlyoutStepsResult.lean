module

public import ThreeBody.SpaceFlyoutStepsReport

/-! # Velocity intervals of global closest approach at fixed speed or energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable {u v w : Pass} (g : Curve φ)

/-- The full interval between each two contact settings contains a
unique safest launch. These constants include the first such interval. -/
structure Optimal (g : Curve φ) (n : ℕ) : Prop where
  location : g.contact (n+1) < cut g n ∧ cut g n < g.contact n
  exists_motion : ∃ D f, MaximalFlight mass initial (Tilt.velocity (φ (cut g n)) (cut g n)) D f
  strongest : ∀ D f, MaximalFlight mass initial (Tilt.velocity (φ (cut g n)) (cut g n)) D f →
    (∀ t ≥ 0, 0 < lengthAt f t) ∧
    (let d := g.contact n-g.contact (n+1)
     62/125*d ≤ cut g n-g.contact (n+1) ∧ cut g n-g.contact (n+1) ≤ 63/125*d ∧
     (62/125*d)^2/4 ≤ minimum f ∧ minimum f ≤ (63/125*d)^2/4) ∧
    ∀ k ∈ Icc (g.contact (n+1)) (g.contact n), k ≠ cut g n →
      ∀ D' f', MaximalFlight mass initial (Tilt.velocity (φ k) k) D' f' → minimum f' < minimum f

theorem optimal (n : ℕ) : Optimal g n := by
  have hh : |cut g n| ≤ 1/100 := tie_in g _ _
  obtain ⟨_,_,_,H⟩ := realize g hh
  refine ⟨interlace g n,⟨_,_,H.launch⟩,?_⟩
  intro D f h
  obtain ⟨F,rfl,rfl⟩ := from_launch g hh h
  refine ⟨fun _ ht => positive_at_tie g F ⟨n,rfl⟩ ht,peak g n F,?_⟩
  intro k hk hne D' f' h'
  have hb : |k| ≤ 1/100 := abs_le.mpr ⟨((abs_le.mp (g.index _).1).1.trans hk.1),
    hk.2.trans (abs_le.mp (g.index _).1).2⟩
  obtain ⟨G,rfl,rfl⟩ := from_launch g hb h'
  exact optimum g n F G hk hne

structure Profile (g : Curve φ) : Prop where
  order : StrictAnti (cut g)
  limit : Tendsto (cut g) atTop (𝓝 g.tuned)
  optimal : ∀ n, Optimal g n
  realized : ∀ k, |k| ≤ 1/100 → ∃ D f τ, Report g k D f τ
  every : ∀ k, |k| ≤ 1/100 → ∀ D f,
    MaximalFlight mass initial (Tilt.velocity (φ k) k) D f → ∃ τ, Report g k D f τ
  stable : ∀ a b, |a| ≤ 1/100 → |b| ≤ 1/100 → ∀ D f D' f',
    MaximalFlight mass initial (Tilt.velocity (φ a) a) D f →
    MaximalFlight mass initial (Tilt.velocity (φ b) b) D' f' →
    |√(minimum f)-√(minimum f')| ≤ 63/125*|a-b|

theorem profile : Profile g := by
  refine ⟨descending g,accumulating g,optimal g,fun _ => realize g,fun _ hk _ _ => applies g hk,?_⟩
  intro a b ha hb D f D' f' h h'
  obtain ⟨F,rfl,rfl⟩ := from_launch g ha h
  obtain ⟨G,rfl,rfl⟩ := from_launch g hb h'
  exact sensitivity g F G

theorem fixed_speed (hp : 1 ≤ p) : Profile (Curve.constant hp) := profile _

theorem fixed_energy (he : -(2/3) ≤ e) :
    Profile (Curve.level he) ∧
    ∀ k, |k| ≤ 1/100 → mass.energyOf initial (Tilt.velocity (Tilt.adjust e k) k) = e :=
  ⟨profile _,fun _ hk => Enclosures.Tune.energy he hk⟩

end Tidal.Shooting.Steps

end ThreeBody.Space
