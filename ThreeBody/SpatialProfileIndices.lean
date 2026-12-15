module

public import ThreeBody.SpatialProfileShift

/-! # Late physical times force late pass numbers -/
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
/-- The index and the nearby time may depend on the launch in any way. -/
def Nearby (G : ∀ j, Sweep (φ (u j)) (u j)) (v : ℕ → ℝ) (i : ℕ → ℕ) : Prop :=
  ∀ᶠ j in atTop, |v j-(G j).date (i j)| ≤ 20

lemma indices (hv : Tendsto v atTop atTop) (hi : Nearby G v i) :
    Tendsto i atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hv.eventually (eventually_ge_atTop (6*((n:ℝ)+1)+20)),hi] with j hj hj'
  have hh := ((G j).date_range (i j)).2
  have h : (n:ℝ) ≤ (i j:ℝ) := by linarith only [hj,(abs_le.mp hj').2,hh]
  exact_mod_cast h

lemma indices_real (hi : Tendsto i atTop atTop) :
    Tendsto (fun j => (i j:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hi)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
