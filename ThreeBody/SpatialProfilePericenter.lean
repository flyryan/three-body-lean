module

public import ThreeBody.SpatialProfileWeights

/-! # A physical time law for every nearby minimum including collisions -/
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
lemma neighboring (g : Laws H c) (hu : Tendsto u atTop (𝓝 H.tuned))
    (hi : Tendsto i atTop atTop) (G : ∀ j, Sweep (φ (u j)) (u j))
    (ha : Tendsto (fun j => w j*(u j-H.contact (i j))) atTop (𝓝 b)) :
    Tendsto (fun j => (w j)^2*lengthAt (G j).f ((G j).date (i j))) atTop
      (𝓝 (quadratic H*b^2)) := by
  have hg := (gain_tends H g.smooth).comp (hu.prodMk hi)
  have h₁ : Tendsto (fun j => passSpin φ (i j) (u j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,gain_eq,sub_self,mul_zero] using
      hg.mul (hu.sub (H.accumulates.comp hi))
  have h₂ : Tendsto (fun j => w j*passSpin φ (i j) (u j)) atTop (𝓝 (response H*b)) := by
    refine (hg.mul ha).congr fun j => ?_
    simp only [Function.comp_apply]
    rw [mul_left_comm,gain_eq]
  rw [show quadratic H*b^2=(response H*b)^2/4 by unfold quadratic; ring]
  refine weighted (h:=fun j => (G j).heat ((G j).tick (i j))) ?_ h₁ h₂
  filter_upwards with j
  rw [passSpin,(G j).measure_eq]
  exact (G j).peri _

variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

theorem physical (g : Laws H c) (hu : Tendsto u atTop (𝓝 H.tuned))
    (hv : Tendsto v atTop atTop)
    (hx : Tendsto (fun j => w j*(u j-H.tuned)) atTop (𝓝 x))
    (hy : Tendsto (fun j => w j/(v j)^2) atTop (𝓝 y)) (hi : Nearby G v i) :
    Tendsto (fun j => (w j)^2*lengthAt (G j).f ((G j).date (i j))) atTop
      (𝓝 (quadratic H*(x-c*P^2*y)^2)) :=
  neighboring g hu (indices hv hi) G (contact_shift F hf g hv hx hy hi)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
