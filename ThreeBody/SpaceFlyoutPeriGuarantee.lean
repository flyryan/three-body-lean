module

public import ThreeBody.SpaceFlyoutPeriBand

/-! # All-time and finite-pass guarantees in Newtonian coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
/-- A request is in units of length d². All positive-time minima lie at the
listed times. The explicit bound for late passes uses their zero-based index. -/
structure Precision (p k d : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  launch : MaximalFlight mass initial (Tilt.velocity p k) D f
  escape : ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t) ∧ HasDerivAt f (deriv f t) t ∧
    HasDerivAt (deriv f) (mass.accel (f t)) t ∧
    500+49/50*p*t ≤ ‖jacobi mass f t‖ ∧ 498 ≤ separation (f t) ∧
    24/25*d^2 < lengthAt f t ∧ lengthAt f t ≤ 11/10
  passes : ∃ τ : ℕ → ℝ, StrictMono τ ∧ Tendsto τ atTop atTop ∧
    (∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n) ∧
    (∀ n : ℕ, τ n ∈ Icc (((n:ℝ)+1)/4) (6*((n:ℝ)+1)) ∧ RadialPhase.Low (lengthAt f) (τ n)) ∧
    ∀ n : ℕ, 30720 ≤ d*((n:ℝ)+1)^2 → lengthAt f (τ n) < 26/25*d^2
  forever : (Average.minima f).NeBot ∧
    Tendsto (lengthAt f) (Average.minima f) (𝓝 (liminf (lengthAt f) atTop)) ∧
    24/25*d^2 < liminf (lengthAt f) atTop ∧ liminf (lengthAt f) atTop < 26/25*d^2

structure Guaranteed (p k d : ℝ) : Prop where
  large : 1 ≤ p
  small : |k| ≤ 1/100
  exists_motion : ∃ D f, Precision p k d D f
  applies : ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → Precision p k d D f

namespace Window
variable {g : Curve φ} (wd : Window g d k)
include wd

theorem orbit (F : Sweep (φ k) k) : Precision (φ k) k d F.D F.f := by
  have C := g.catalog F
  obtain ⟨ht,hv,_⟩ := C.late
  refine ⟨C.launch,?_,⟨F.date,F.dates,F.increasing_time,fun _ h₀ => F.all_dates h₀,
    fun i => ⟨F.date_range i,F.physical_low i⟩,wd.ceiling F⟩,ht,hv,wd.limit F⟩
  intro t ht
  obtain ⟨hd,hs,hr,he⟩ := F.duration ht
  have hl := wd.floor F ht
  have ho := (F.regular ht).mpr ((by have := wd.pos; positivity : 0 < 24/25*d^2).trans hl)
  obtain ⟨hv,ha⟩ := C.newton t ht ho
  exact ⟨hd,ho,hv,ha,he,hs,hl,hr⟩

theorem guarantee : Guaranteed (φ k) k d := by
  obtain ⟨F⟩ := g.pull wd.permitted
  refine ⟨g.fast _,wd.permitted,⟨_,_,wd.orbit F⟩,?_⟩
  intro D f H₀
  have R : Trial (φ k) k D f := ⟨H₀,g.fast _,wd.permitted⟩
  obtain ⟨α,Hα⟩ := R.exists_ray
  exact wd.orbit ⟨D,f,α,R,Hα⟩

end Window

end Tidal.Shooting.Depth

end ThreeBody.Space
