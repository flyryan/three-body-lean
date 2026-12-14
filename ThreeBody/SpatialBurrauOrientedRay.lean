module

public import ThreeBody.SpatialBurrauPhaseGap

/-! # Choosing a point of the final ellipse by an oriented horizontal ray -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

/-- Planar dot product of the first two coordinates. -/
def horiz (u v : E) : ℝ := u 0*v 0+u 1*v 1

lemma horiz_pos (h : x 0 ≠ 0 ∨ x 1 ≠ 0) : 0 < horiz x x := by
  unfold horiz
  rcases h with h|h
  · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg (x 1)]
  nlinarith only [sq_pos_of_ne_zero h,sq_nonneg (x 0)]

lemma Elliptic.horiz_pos (h : Elliptic A B) (hx : x ∈ locus A B) :
    0 < horiz x x := by
  apply Burrau.horiz_pos
  by_contra! hn
  have hz := h.same_height (y:=0) hx.1 (inner_zero_right _)
    (by simpa using hn.1) (by simpa using hn.2)
  have hw : radial B x = rectum A := hx.2
  have hp := h.length_pos
  rw [←hw,hz] at hp
  simp [radial] at hp

lemma ray_coords (h : 0 < horiz L L) (hd : det L x = 0) :
    x 0 = (horiz L x/horiz L L)*L 0 ∧ x 1 = (horiz L x/horiz L L)*L 1 := by
  unfold det at hd
  constructor
  · field_simp
    unfold horiz
    linear_combination -L 1*hd
  field_simp
  unfold horiz
  linear_combination L 0*hd

/-- Crossing the prescribed oriented ray in the horizontal plane
picks out exactly the desired point of the spatial ellipse. -/
lemma Elliptic.hit (h : Elliptic A B) (hl : L ∈ locus A B)
    (hd : det L x = 0) (hp : 0 < horiz L x) : point A B x = L := by
  have hk := h.horiz_pos hl
  let m := horiz L x/horiz L L
  have hm : 0 < m := div_pos hp hk
  obtain ⟨h₀,h₁⟩ := ray_coords hk hd
  have he : flatten A x = m • L := by
    refine h.same_height (h.flat_perp x) ?_ ?_ ?_
    · rw [real_inner_smul_right,hl.1,mul_zero]
    · rw [(flat_part A x).1,PiLp.smul_apply,smul_eq_mul]
      exact h₀
    rw [(flat_part A x).2,PiLp.smul_apply,smul_eq_mul]
    exact h₁
  have hr : radial B L = rectum A := hl.2
  rw [point,he,radial_scaling _ _ hm.le,hr,smul_smul]
  have hh : rectum A / (m*rectum A)*m = 1 := by
    have hl' := h.length_pos
    field_simp
  rw [hh,one_smul]

end Burrau

end ThreeBody.Space
