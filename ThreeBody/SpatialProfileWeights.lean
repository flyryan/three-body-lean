module

public import ThreeBody.SpatialProfileIndices

/-! # Weighted clock transfer without a relation between launch error and time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

theorem transfer (hv : Tendsto v atTop atTop)
    (hx : Tendsto (fun j => w j*(u j-H.tuned)) atTop (𝓝 x))
    (hy : Tendsto (fun j => w j/(v j)^2) atTop (𝓝 y)) (hi : Nearby G v i) :
    Tendsto (fun j => w j/((i j:ℝ)+1)^2) atTop (𝓝 (y*P^2)) := by
  have hj := indices hv hi
  have hl := hy.mul ((hf.comp hj).pow 2)
  have h₀ : Tendsto (fun j => w j/((i j:ℝ)+1)^2-w j/(v j)^2*
      (F.date (i j)/((i j:ℝ)+1))^2) atTop (𝓝 0) := by
    have hh := (((hy.abs.const_mul (20+budget H)).add
      (hx.abs.const_mul (64*budget H))).const_mul 32).div_atTop (indices_real hj)
    apply squeeze_zero_norm' _ hh
    filter_upwards [hv.eventually (eventually_ge_atTop 20),hi] with j ht hd
    rw [Real.norm_eq_abs]
    exact shifted H F (G j) (i j) ht hd (w j)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h₀.add hl

lemma contact_shift (g : Laws H c) (hv : Tendsto v atTop atTop)
    (hx : Tendsto (fun j => w j*(u j-H.tuned)) atTop (𝓝 x))
    (hy : Tendsto (fun j => w j/(v j)^2) atTop (𝓝 y)) (hi : Nearby G v i) :
    Tendsto (fun j => w j*(u j-H.contact (i j))) atTop (𝓝 (x-c*P^2*y)) := by
  have ht := (transfer F hf hv hx hy hi).mul (g.offset.comp (indices hv hi))
  rw [show x-c*P^2*y=x-y*P^2*c by ring]
  refine (hx.sub ht).congr fun j => ?_
  simp only [Function.comp_apply]
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity : ((i j:ℝ)+1)^2 ≠ 0)]
  ring

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
