module

public import ThreeBody.SpaceNewtonTwelve
public import ThreeBody.SevenNeighborhood

/-! # Starting from inexact real positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- A rational initial record whose error entries cover nearby real
positions and velocities in the maximum of the three Euclidean norms. -/
def startBox (p : Enclosures.Problem) (x v : ℚ) : Box :=
  ⟨0,p.X,p.V,x,v⟩

lemma at_start {p : Enclosures.Problem} {x v : ℚ} (hQ : Sundman.ordinary Q)
    (H : MaximalFlight M Q V D F)
    (hq : ‖Q - Search.realize p.X‖ ≤ (x:ℝ)) (hv : ‖V - Search.realize p.V‖ ≤ (v:ℝ)) :
    At (startBox p x v) D F := by
  refine ⟨by simpa only [startBox,Rat.cast_zero] using H.flight.origin,?_,?_⟩
  · simpa only [startBox,Rat.cast_zero,H.position] using hQ
  simp only [Holds,startBox,Rat.cast_zero,H.position,H.velocity.deriv]
  exact ⟨hq,hv⟩

/-- Nine independent real coordinate tolerances. -/
def Box9 (r : ℝ) (X Y : Triple3) :=
  ∀ i, |X.1 i - Y.1 i| ≤ r ∧ |X.2.1 i - Y.2.1 i| ≤ r ∧ |X.2.2 i - Y.2.2 i| ≤ r

lemma radius_sq {u v : E} (h : ∀ i, |u i - v i| ≤ r) :
    ‖u-v‖^2 ≤ 3*r^2 := by
  rw [norm3]
  have hs : ∀ i, (u-v) i ^ 2 ≤ r^2 := by
    intro i
    change (u i - v i)^2 ≤ r^2
    exact sq_le_sq.mpr ((h i).trans (le_abs_self _))
  linarith only [hs 0,hs 1,hs 2]

lemma radius {u v : E} (h : ∀ i, |u i - v i| ≤ r) : ‖u - v‖ ≤ 2*r := by
  have hr := (abs_nonneg _).trans (h 0)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*r)).mp
    ((radius_sq h).trans (by nlinarith only [sq_nonneg r]))

theorem Box9.norm (h : Box9 r X Y) : ‖X-Y‖ ≤ 2*r :=
  join_bound (radius (fun i => (h i).1)) (radius (fun i => (h i).2.1))
    (radius (fun i => (h i).2.2))

lemma Box9.nearby (h : Box9 r X Y) (hr : r ≤ 1/65536) : Seven.nearby X Y :=
  fun i => ⟨(h i).1.trans hr,(h i).2.1.trans hr,(h i).2.2.trans hr⟩

lemma Box9.refl (hr : 0 ≤ r) (X : Triple3) : Box9 r X X := by
  simp [Box9,hr]

lemma initial_clear : Apart Seven.initial 3 := by
  constructor
  · apply le_trans _ (PiLp.norm_apply_le _ 1)
    norm_num [Seven.initial,Seven.vector,Real.norm_eq_abs]
  constructor
  · apply le_trans _ (PiLp.norm_apply_le _ 0)
    norm_num [Seven.initial,Seven.vector,Real.norm_eq_abs]
  apply le_trans _ (PiLp.norm_apply_le _ 1)
  norm_num [Seven.initial,Seven.vector,Real.norm_eq_abs]

theorem Box9.clear (h : Box9 r Q Seven.initial) (hr : r ≤ 1/65536) : Apart Q 2 :=
  (initial_clear.weaken (d := 2+2*(2*r)) (by linarith)).move h.norm

end Newton.Family

end ThreeBody.Space
