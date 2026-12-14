module

public import ThreeBody.SpatialTidalEscape

/-! # Outer distance and ordinary motion for an inner pair in a fixed annulus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- The close pair is neither arbitrarily tight nor unbounded on a complete
future interval. This hypothesis makes no assertion about the third body. -/
structure Annulus (f : ℝ → Triple3) (D : Set ℝ) (T a B : ℝ) : Prop where
  lower : 0 < a
  domain : Ici T ⊆ D
  pairBounds : ∀ t ≥ T, a ≤ ‖pair (f t)‖ ∧ ‖pair (f t)‖ ≤ B

def rho (M : Masses) (f : ℝ → Triple3) (t : ℝ) := ‖Flyout.offset M (f t)‖
def velocity (M : Masses) (f : ℝ → Triple3) (t : ℝ) := Flyout.speed M (f t) (deriv f t)
def gap (M : Masses) (f : ℝ → Triple3) (B t : ℝ) := rho M f t - B

lemma left_unit (M : Masses) : Flyout.left M ≤ 1 := by
  linarith only [Flyout.split M,Flyout.right_pos M]

lemma right_unit (M : Masses) : Flyout.right M ≤ 1 := by
  linarith only [Flyout.split M,Flyout.left_pos M]

/-- At a positive outer gap the speed exceeds the Kepler escape speed
computed at the conservative distance ρ−B. -/
structure Breakout (M : Masses) (f : ℝ → Triple3) (B t : ℝ) : Prop where
  far : 0 < gap M f B t
  positive : 0 < velocity M f t
  energy : 2*(M.G*M.total) / gap M f B t < velocity M f t ^ 2

lemma Annulus.upper (h : Annulus f D T a B) : 0 < B :=
  h.lower.trans_le ((h.pairBounds T le_rfl).1.trans (h.pairBounds T le_rfl).2)

/-- Auxiliary constants for the comparison inequalities. At this point
the parameter j is only a way of representing the spatial lower bound. -/
def Annulus.scale (h : Annulus f D T a B) (M : Masses) (hv : 0 < v) : Bounds M :=
  ⟨B,1,v,√(2*M.G*(M.m₂+M.m₃)*a),h.upper,left_unit M,right_unit M,hv,
    Real.sqrt_pos.mpr (by
      have := h.lower
      have := M.grav
      have := M.h₂
      have := M.h₃
      positivity)⟩

lemma Annulus.minimum (h : Annulus f D T a B) (M : Masses) (hv : 0 < v) :
    (h.scale M hv).minimum = a := by
  have hd : 0 < 2*M.G*(M.m₂+M.m₃) :=
    mul_pos (mul_pos (by norm_num) M.grav) (add_pos M.h₂ M.h₃)
  change (√(2*M.G*(M.m₂+M.m₃)*a))^2 / _ = _
  rw [Real.sq_sqrt (mul_pos hd h.lower).le]
  exact (div_eq_iff hd.ne').mpr (mul_comm _ _)

lemma Annulus.distance (h : Annulus f D T a B) (M : Masses) (hv : 0 < v) (t : ℝ) :
    (h.scale M hv).gap (f t) = gap M f B t := by
  change rho M f t - 1*B = _
  rw [one_mul]
  rfl

lemma Annulus.zone (h : Annulus f D T a B) (hv : 0 < v)
    (ht : T ≤ t) (hd : 0 < gap M f B t) : (h.scale M hv).Zone (f t) :=
  ⟨by rwa [h.distance], (h.pairBounds t ht).2,by rw [h.minimum]; exact (h.pairBounds t ht).1⟩

lemma Annulus.motion (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (ht : T ≤ t) (hd : 0 < gap M f B t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (M.accel (f t)) t := by
  have hm := (H.flight.laws t (h.domain ht)).regular (h.zone zero_lt_one ht hd).ordinary
  exact ⟨hm.2.1.hasDerivAt,hm.2.2⟩

lemma Annulus.continuous (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (ht : T ≤ t) : ContinuousAt (gap M f B) t :=
  ((Flyout.offset_cont M).continuousAt.comp (H.flight.laws _ (h.domain ht)).cont).norm.sub
    continuousAt_const

lemma Annulus.rate (h : Annulus f D T a B) (H : MaximalFlight M Q V D f)
    (ht : T ≤ t) (hd : 0 < gap M f B t) :
    HasDerivAt (gap M f B) (velocity M f t) t := by
  have hm := h.motion H ht hd
  exact (Newton.Transport.length_deriv (Flyout.offset_deriv M hm.1)
    (h.zone zero_lt_one ht hd).radius).sub_const _

end Detection

end Tidal

end ThreeBody.Space
