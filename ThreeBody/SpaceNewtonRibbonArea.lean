module

public import ThreeBody.SpaceNewtonRibbonTube

/-! # Differentiate the certified squared-distance residual up to order two -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

def separation (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  edge i (g.run R x t)
def relspeed (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  edge i (g.speed R x t)
def relaccel (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  edge i (g.bend R x t)

def optic (g : Sheet) (i : Pair) := (pick i g.optics).distance

lemma atScale_deriv (R : ℕ) (f : Table) (x t : ℝ) :
    HasDerivAt (atScale R f x) (atScale R (diff f) x t) t :=
  (val_deriv f x t).div_const R

lemma separation_deriv (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :
    HasDerivAt (separation R g i x) (relspeed R g i x t) t :=
  edge_deriv i (atTime_deriv R g.position x t)

lemma relspeed_deriv (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :
    HasDerivAt (relspeed R g i x) (relaccel R g i x t) t :=
  edge_deriv i (atTime_deriv R (nextTime g.position) x t)

def area (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  (R:ℝ)^2 * (‖separation R g i x t‖^2 - atScale R (optic g i) x t ^2)
def gapRadial (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  radialPair (separation R g i x) (relspeed R g i x) t -
  atScale R (optic g i) x t * atScale R (diff (optic g i)) x t
def gapSlope (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :=
  slopePair (separation R g i x) (relspeed R g i x) (relaccel R g i x) t -
  (atScale R (optic g i) x t * atScale R (diff (diff (optic g i))) x t +
    atScale R (diff (optic g i)) x t ^ 2)

lemma area_deriv (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :
    HasDerivAt (area R g i x) ((R:ℝ)^2 * (2 * gapRadial R g i x t)) t := by
  have he := (((separation_deriv R g i x t).norm_sq).sub
    ((atScale_deriv R (optic g i) x t).pow 2)).const_mul ((R:ℝ)^2)
  unfold gapRadial radialPair
  convert he using 1
  · rfl
  simp only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by rfl,pow_one]
  ring

lemma gapRadial_deriv (R : ℕ) (g : Sheet) (i : Pair) (x t : ℝ) :
    HasDerivAt (gapRadial R g i x) (gapSlope R g i x t) t := by
  have hv := ((separation_deriv R g i x t).inner ℝ (relspeed_deriv R g i x t)).sub
    ((atScale_deriv R (optic g i) x t).mul (atScale_deriv R (diff (optic g i)) x t))
  unfold gapSlope slopePair
  convert hv using 1
  · rfl
  ring

lemma area_unscale (hr : 0 < R) {a b : ℝ} (he : |(R:ℝ)^2*(2*a)| ≤ L.tol*b) :
    |a| ≤ (L.error R:ℝ)*b := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at he
  rw [Layout.error_eq,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [he,mul_nonneg (sq_nonneg (R:ℝ)) (abs_nonneg a)]

theorem Sheet.area_jet (hr : 0 < R) (hp : 0 < g.layout.bits)
    (hg : g.test L₀ R = true) (i : Pair) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |gapRadial R g i x t| ≤ (g.layout.error R:ℝ)*g.layout.places ∧
    |gapSlope R g i x t| ≤ (g.layout.error R:ℝ)*g.layout.places^2 := by
  have hu (t : ℝ) : Code.Says g.layout.bits g.layout.stride x t (g.squareCode i)
      (area R g i x t) := by
    have hh := g.area_read i x t
    rw [g.area_scale hr i x t] at hh
    exact hh
  have hv (s : ℝ) : HasDerivAt (fun t => (R:ℝ)^2*(2*gapRadial R g i x t))
      ((R:ℝ)^2*(2*gapSlope R g i x s)) s :=
    ((gapRadial_deriv R g i x s).const_mul 2).const_mul _
  have h₀ := Layout.jets (g:=fun t => (R:ℝ)^2*(2*gapRadial R g i x t))
    (G:=fun t => (R:ℝ)^2*(2*gapSlope R g i x t)) hu hp
    (g.area_test hg i) hx ht (area_deriv R g i x) hv
  exact ⟨area_unscale hr h₀.2.1,area_unscale hr h₀.2.2⟩

end Ribbon

end Newton

end ThreeBody.Space
