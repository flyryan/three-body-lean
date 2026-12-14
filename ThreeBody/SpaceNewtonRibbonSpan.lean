module

public import ThreeBody.SpaceNewtonRibbonArea

/-! # Upper bounds for fitted gaps and errors in radial products -/
@[expose] public section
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

def span3 (f : Tip) : ℕ := mass f.1 + mass f.2.1 + mass f.2.2
def totalSpan (f : Net) : ℕ := max (span3 f.1) (max (span3 f.2.1) (span3 f.2.2))
def reach (g : Sheet) : ℕ :=
  let q := g.position
  let v := nextTime q
  max (totalSpan q) (max (totalSpan v) (totalSpan (nextTime v)))

lemma tip_span (f : Tip) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖tip f x t‖ ≤ span3 f := by
  apply (norm_le_abs _).trans
  rw [span3,Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (val_cost _ hx ht) (val_cost _ hx ht)) (val_cost _ hx ht)

lemma net_span (f : Net) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖net f x t‖ ≤ totalSpan f := by
  simp only [net,Prod.norm_def,totalSpan,Nat.cast_max]
  exact max_le_max (tip_span _ hx ht) (max_le_max (tip_span _ hx ht) (tip_span _ hx ht))

lemma edge_le (i : Pair) (h : ‖P‖ ≤ y) : ‖edge i P‖ ≤ 2*y := by
  obtain ⟨a,b,c⟩ := split_bound h
  rw [two_mul]
  cases i
  · exact (norm_sub_le _ _).trans (add_le_add b a)
  · exact (norm_sub_le _ _).trans (add_le_add c b)
  exact (norm_sub_le _ _).trans (add_le_add c a)

def cap (R : ℕ) (g : Sheet) : ℚ := 2 * (reach g/R:ℚ)
def tol (R : ℕ) (g : Sheet) (r : Bill) : ℚ := 2 * max r.dq (g.short R * r.dv)
def productFee (M d : ℚ) := d*M + d*(M+d)

def radialFee (R : ℕ) (g : Sheet) (r : Bill) : ℚ :=
  productFee (cap R g) (tol R g r) + g.layout.error R * g.layout.places
def slopeFee (R : ℕ) (g : Sheet) (r : Bill) : ℚ :=
  2 * productFee (cap R g) (tol R g r) + g.layout.error R * g.layout.places^2

lemma fit_span {f : Net} (ha : totalSpan f ≤ reach g) (R : ℕ) (i : Pair)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) : ‖edge i (atTime R f x t)‖ ≤ cap R g := by
  simp only [cap,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  apply edge_le
  rw [atTime,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((net_span f hx ht).trans (by exact_mod_cast ha)) (by positivity)

lemma bounds_fit (R : ℕ) (g : Sheet) (i : Pair) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖separation R g i x t‖ ≤ cap R g ∧ ‖relspeed R g i x t‖ ≤ cap R g ∧
      ‖relaccel R g i x t‖ ≤ cap R g :=
  ⟨fit_span (f:=g.position) (le_max_left _ _) R i hx ht,
    fit_span (f:=nextTime g.position) (le_max_of_le_right (le_max_left _ _)) R i hx ht,
    fit_span (f:=nextTime (nextTime g.position)) (le_max_of_le_right (le_max_right _ _)) R i hx ht⟩

lemma Tube.gaps (ht : Tube C b₁ g r₁ M x F t) (i : Pair) :
    let s := b₁.time C.size x
    let h := timeValue C.size g.span x
    let δ := (tol C.size g r₁:ℝ)
    ‖approach F i s h t - separation C.size g i x t‖ ≤ δ ∧
    ‖measuredVelocity F i s h t - relspeed C.size g i x t‖ ≤ δ ∧
    ‖measuredAccel M F i s h t - relaccel C.size g i x t‖ ≤ δ := by
  simp only [tol,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_max]
  exact ⟨edge_error i (ht.position.le.trans (le_max_left _ _)),
    edge_error i (ht.velocity.trans (le_max_right _ _)),
    edge_error i (ht.acceleration.trans (le_max_right _ _))⟩

lemma estimated_inner {u v w z₀ : E} {c e : ℚ}
    (ha : ‖u-v‖ ≤ e) (hb : ‖w-z₀‖ ≤ e) (hu : ‖v‖ ≤ c) (hw : ‖z₀‖ ≤ c) :
    |⟪u,w⟫-⟪v,z₀⟫| ≤ (productFee c e:ℝ) := by
  simp only [productFee,Rat.cast_add,Rat.cast_mul]
  exact scalar_defect ha hb hu hw

end Ribbon

end Newton

end ThreeBody.Space
