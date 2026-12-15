module

public import ThreeBody.SpaceFlyoutRadialRepeat

/-! # Only two possible types of limiting periodic position -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {X : ℝ → E}

lemma radial_has_zero (d : E) (θ : ℝ) (hk : 0 < k) (hl : 0 < l) :
    ∃ t, radial k l θ t • d = 0 := by
  refine ⟨-θ/(l^3/k),?_⟩
  have h : radial k l θ (-θ/(l^3/k)) = 0 := by
    rw [radial_zero θ _ hk hl,mul_div_cancel₀ _ (div_pos (pow_pos hl _) hk).ne',
      neg_add_cancel]
    exact ⟨0,by simp⟩
  rw [h,zero_smul]

/-- The distinction is about zeros of the comparison motion. It does
not assert the existence of any actual binary contact on that tail. -/
theorem nonsingular_iff (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (hh : Repeats f X) :
    Detection.Hyperbolic M D f ↔ ∀ t, X t ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨_,_,Y,_,hy⟩ := (Scattering.kepler_iff H).mp hi
    rw [hh.unique (repeat_ellipse hy)]
    obtain ⟨_,hb⟩ := hy.1
    exact fun t => norm_pos_iff.mp (hb.clear t)
  contrapose!
  intro hi
  obtain ⟨_,θ,_,d,_,_,_,hl,_,_,_,_,_,_,hx,_⟩ := spatial (Ejection.journey H) h hi
  rw [hh.unique (repeat_line (gm_pos M) hl hx)]
  exact radial_has_zero d θ (gm_pos M) hl

/-- The geometric criterion forces either an ordinary two-body ellipse or
the rectilinear collision-ejection law at a fixed epoch. -/
theorem classification (H : MaximalFlight M Q V D f) (hl : Linear M D f)
    (hx : Repeats f X) :
    (∀ t, X t ≠ 0) ∧ (∃ Y, Scattering.Asymptote M f X Y) ∧
      Tracks 2 (fun t => pair (f t)) X ∨
    (∃ t, X t = 0) ∧ Close (fun t => pair (f t)) X ∧
      ∃ (l θ : ℝ) (d : E) (p : ℝ → ℝ) (T C : ℝ), 0 < l ∧ ‖d‖ = 1 ∧
        X = (fun t => radial (gm M) l θ t • d) ∧
        Schedule f (gm M/l^2) (l^3/gm M) θ p T C := by
  have h := hx.outcome hl
  by_cases hi : Detection.Hyperbolic M D f
  · obtain ⟨_,_,⟨K,l,ha⟩,_⟩ := Scattering.quantified H hi
    left
    refine ⟨(nonsingular_iff H h hx).mp hi,?_⟩
    rw [hx.unique (repeat_ellipse ha.matching)]
    exact ⟨⟨_,ha.matching⟩,ha.position⟩
  obtain ⟨l,θ,_,d,p,T,C,hk,_,hd,_,_,_,_,hc,hg⟩ := spatial (Ejection.journey H) h hi
  have he := hx.unique (repeat_line (gm_pos M) hk hc)
  rw [he]
  exact Or.inr ⟨radial_has_zero d θ (gm_pos M) hk,hc,l,θ,d,p,T,C,hk,hd,rfl,hg⟩

theorem negative_ray (H : MaximalFlight M Q V D f) (he : M.energyOf Q V < 0) :
    Ejection.Ejected D f ↔ Linear M D f ∧ ∃! X, Repeats f X :=
  (BoundedPair.negative_iff (Ejection.journey H) he).symm.trans (periodic_iff H)

theorem nonnegative_pair (H : MaximalFlight M Q V D f) (he : 0 ≤ M.energyOf Q V) :
    BoundedPair.Confined D f ↔ Linear M D f ∧ ∃! X, Repeats f X :=
  (BoundedPair.nonnegative_iff (Ejection.journey H) he).symm.trans (periodic_iff H)

end RadialPhase
end Tidal

end ThreeBody.Space
