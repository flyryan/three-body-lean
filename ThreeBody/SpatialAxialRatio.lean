module

public import ThreeBody.SpatialAxialTest
public import ThreeBody.SpatialAxialDirection

/-! # The two measured angular factors determine the mass ratio -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial

variable {l : ℝ}

lemma gain_formula (hh : 1 + ratioOf M=(1+l)*(1+ratioOf N))
    (ha : contrast M 2=contrast N (aspect y w)) :
    (signed N y w*(1+ratioOf M))^2 * (27*(1+l)) =
      36*weight N^2*imbalance N^2*gain l := by
  have hn := ratio_pos N
  have hm := ratio_pos M
  have hl : aspect y w * (1+l)=2 := by
    rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity),hh] at ha
    apply mul_right_cancel₀ (by positivity : 1 + ratioOf N ≠ 0)
    linarith only [ha]
  have hx : cosine y w^2 * (27*(1+l))=9*(3+l) := by
    rw [cosine_sq] at hl
    linarith only [hl]
  have hk : signed N y w*(1+ratioOf M)=
      weight N*imbalance N*cosine y w*(2*(3-2*l)) := by
    rw [signed,hh,mul_assoc]
    congr 1
    field_simp
    linarith only [hl]
  rw [hk]
  unfold gain
  linear_combination 4*weight N^2*imbalance N^2*(3-2*l)^2*hx

lemma true_size (ha : aspect x d=2) :
    (signed M x d*(1+ratioOf M))^2=36*weight M^2*imbalance M^2 := by
  have hm := ratio_pos M
  have hc : cosine x d^2=1 := by rw [cosine_sq] at ha;linarith
  rw [signed,ha]
  field_simp
  linear_combination 36 * weight M^2 * imbalance M^2 * hc

theorem ratio_unique (h : Allowed M) (hs : signature M=signature N) (hc : marker M=marker N)
    (ha : aspect x d=2) (hb : aspect y w ≤ 2)
    (he : contrast M (aspect x d)=contrast N (aspect y w))
    (hf : signed M x d=signed N y w) :
    ratioOf M=ratioOf N := by
  rw [ha] at he
  have hm := ratio_pos M
  have hn := ratio_pos N
  have hu : ratioOf N ≤ ratioOf M := by
    have hi := he
    rw [contrast,contrast,div_eq_div_iff (by positivity) (by positivity)] at hi
    nlinarith only [hi,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1+ratioOf M)]
  by_contra hd
  let l := (ratioOf M-ratioOf N)/(1+ratioOf N)
  have hh : 1+ratioOf M=(1+l)*(1+ratioOf N) := by unfold l; field_simp; ring
  have hi := gain_formula hh he
  rw [←hf,true_size ha] at hi
  have hr := separates h hs hc (hu.lt_of_ne (Ne.symm hd)) rfl rfl
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_lt_iff₀ (pow_pos (weight_pos M) 2)] at hr
  unfold l at hi
  linarith only [hi,hr]

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
