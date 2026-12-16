module

public import ThreeBody.SpatialMagicEscape

/-! # The three monotone quantities in the scalar equation -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

def width (r : ℝ) := (r^2+1)/(r-1)^2
def height (r : ℝ) := r^2/(3*(r+1)*(4*r^2+r+1))
def barrier (v : ℝ) := 1+1/(v*(v+1))

lemma main (hr : 1<r) : Curve r (split r) (multiplier r) (ratio r) := ⟨hr,rfl,rfl,rfl⟩

lemma width_pos (hr : 1<r) : 0 < width r := by
  have h := sub_pos.mpr hr
  rw [width]
  positivity

lemma height_pos (hr : 1<r) : 0 < height r := by
  have h := (main hr).pos
  rw [height]
  positivity

lemma change_origin (h : a<b) : ∃ z : ℝ, 0<z ∧ b=a+z :=
  ⟨b-a,sub_pos.mpr h,by ring⟩

lemma width_lt (ha : 1<a) (hb : a<b) : width b<width a := by
  have h := sub_pos.mpr ha
  have k := sub_pos.mpr (ha.trans hb)
  rw [width,width,div_lt_div_iff₀ (by positivity) (by positivity),←sub_pos]
  obtain ⟨x,hx,rfl⟩ := change_origin ha
  obtain ⟨y,hy,rfl⟩ := change_origin hb
  ring_nf
  positivity

lemma height_lt (ha : 1<a) (hb : a<b) : height b<height a := by
  have h := (main ha).pos
  have k := h.trans hb
  rw [height,height,div_lt_div_iff₀ (by positivity) (by positivity),←sub_pos]
  obtain ⟨x,hx,rfl⟩ := change_origin ha
  obtain ⟨y,hy,rfl⟩ := change_origin hb
  ring_nf
  positivity

lemma multiplier_lt (ha : 1<a) (hb : a<b) : multiplier b<multiplier a := by
  have h := (main ha).pos
  have k := h.trans hb
  have hp := (main ha).left
  have hq := (main (ha.trans hb)).left
  rw [←sq_lt_sq₀ hq.le hp.le,(main ha).root,(main (ha.trans hb)).root,
    square,square,split,split]
  field_simp
  rw [←sub_pos]
  obtain ⟨x,hx,rfl⟩ := change_origin ha
  obtain ⟨y,hy,rfl⟩ := change_origin hb
  ring_nf
  positivity

lemma barrier_lt (ha : 1<a) (hb : a<b) : barrier (multiplier a)<barrier (multiplier b) := by
  have hp := (main ha).left
  have hq := (main (ha.trans hb)).left
  have hh := multiplier_lt ha hb
  rw [barrier,barrier,add_lt_add_iff_left,one_div_lt_one_div (by positivity) (by positivity)]
  exact mul_lt_mul_of_pos_right hh (by positivity) |>.trans
    (mul_lt_mul_of_pos_left (add_lt_add_left hh 1) hp)

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
