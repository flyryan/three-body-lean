module

public import ThreeBody.SpaceFlyoutPeriExceptional

/-! # The two real launches and their complete physical futures -/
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
open Pass
variable (g : Curve φ)

structure Branches (g : Curve φ) (r a b : ℝ) : Prop where
  left : |a| ≤ 1/100 ∧ a < g.tuned
  right : |b| ≤ 1/100 ∧ g.tuned < b
  attained : (∃ F : Sweep (φ a) a, liminf (lengthAt F.f) atTop = r) ∧
             (∃ F : Sweep (φ b) b, liminf (lengthAt F.f) atTop = r)
  readings : ∀ k, ∀ F : Sweep (φ k) k, liminf (lengthAt F.f) atTop = r ↔ k = a ∨ k = b
  late : ∀ k, k = a ∨ k = b → ∀ F : Sweep (φ k) k,
    (Average.minima F.f).NeBot ∧ Tendsto (lengthAt F.f) (Average.minima F.f) (𝓝 r)
  lower : ∀ F : Sweep (φ a) a, ∀ t ≥ 0,
    t ∈ F.D ∧ Sundman.ordinary (F.f t) ∧ HasDerivAt F.f (deriv F.f t) t ∧
      HasDerivAt (deriv F.f) (mass.accel (F.f t)) t ∧
      500+49/50*φ a*t ≤ ‖jacobi mass F.f t‖ ∧ 498 ≤ separation (F.f t) ∧
      24/25*r ≤ lengthAt F.f t ∧ lengthAt F.f t ≤ 11/10
  upper : ∀ F : Sweep (φ b) b,
    ((∀ t ≥ 0, Sundman.ordinary (F.f t)) ↔ r ∉ range (exceptional g)) ∧
    ((∃! t, 0 ≤ t ∧ ¬ Sundman.ordinary (F.f t)) ↔ r ∈ range (exceptional g)) ∧
    (∀ n, lengthAt F.f (F.date n) = 0 ↔ r = exceptional g n)

theorem branches (hr : 0 < r) (hu : r ≤ cap) : ∃ a b, Branches g r a b := by
  obtain ⟨a,b,ha,hb,hl,hh,_,_,fa,fb,hm⟩ := final.two g hr hu
  rw [final_center] at hl hh
  refine ⟨a,b,⟨ha,hl⟩,⟨hb,hh⟩,⟨fa,fb⟩,hm,?_,?_,?_⟩
  · intro k hk F
    have he : liminf (lengthAt F.f) atTop = r := (hm k F).mpr hk
    obtain ⟨ht,hc,_⟩ := F.minima_law
    rw [←he]
    exact ⟨ht,hc⟩
  · intro F t ht
    obtain ⟨hy,hx,hu,hg⟩ := F.duration ht
    have hf := Pass.left_floor g F hl.le ht
    rw [(hm a F).mpr (Or.inl rfl)] at hf
    have ho := (F.regular ht).mpr ((by positivity : 0 < 24/25*r).trans_le hf)
    obtain ⟨hv,he⟩ := (g.catalog F).newton t ht ho
    exact ⟨hy,ho,hv,he,hg,hx,hf,hu⟩
  intro F
  have he : liminf (lengthAt F.f) atTop = r := (hm b F).mpr (Or.inr rfl)
  rw [←he]
  have hh' := upper_safe g F hh
  refine ⟨hh',?_,upper_collision g F hh⟩
  rw [g.one_collision (g.catalog F)]
  rw [g.never (g.catalog F)] at hh'
  exact not_iff_not.mp hh'

theorem fixed_speed (hp : 1 ≤ p) (hr : 0 < r) (hu : r ≤ cap) :
    ∃ a b, Branches (Curve.constant hp) r a b := branches (Curve.constant hp) hr hu

theorem fixed_energy (he : -(2/3) ≤ e) (hr : 0 < r) (hu : r ≤ cap) :
    ∃ a b, Branches (Curve.level he) r a b ∧
      mass.energyOf initial (Tilt.velocity (Tilt.adjust e a) a) = e ∧
      mass.energyOf initial (Tilt.velocity (Tilt.adjust e b) b) = e := by
  obtain ⟨a,b,both⟩ := branches (Curve.level he) hr hu
  exact ⟨a,b,both,Enclosures.Tune.energy he both.left.1,
    Enclosures.Tune.energy he both.right.1⟩

end Tidal.Shooting.Depth

end ThreeBody.Space
