module

public import ThreeBody.SpatialTimeMirrorCheck
public import ThreeBody.CircleTest

/-! # Reversing time and exchanging the colliding partners -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


/-- Swap the two colliding bodies at the same time as reversing
velocity. Their common change of sign preserves the component y. -/
def opposite (i : Data) := { i with p := -i.p, z := -i.z, w := -i.w }

lemma possible (hi : Possible i) : Possible (opposite i) :=
  ⟨hi.size,hi.cusp,hi.single,hi.apart,hi.balance,by simpa [opposite] using hi.gravity,
    by simpa [opposite] using hi.cosine,by simpa [opposite] using hi.speed,
    by simpa [opposite] using hi.gram⟩

lemma scale (h : ScaleFor i M R ℓ) : ScaleFor (opposite i) (Relabel.reverse M) R ℓ := by
  refine ⟨h.far,h.close,?_,?_,?_,h.single,?_,?_,?_⟩
  · rw [outerMass,Transpose.total]
    change M.m₁*(M.m₃+M.m₂)/M.total*R^2=i.I
    rw [add_comm M.m₃]
    exact h.weight
  · change M.m₃*M.m₂/(M.m₃+M.m₂)*ℓ^2=i.Λ
    rw [add_comm M.m₃,mul_comm M.m₃]
    exact h.cusp
  · rw [Transpose.total];exact h.full
  · rw [h.cube,gm,gm]
    simp [Relabel.reverse,add_comm]
  · simp only [left,right,Relabel.reverse,opposite,←h.shift]
    rw [add_comm M.m₃]
    ring
  · simp only [left,right,Relabel.reverse,opposite,←h.mix]
    rw [add_comm M.m₃]
    ring

set_option maxHeartbeats 1200000 in
lemma checked (i : Data) (hn : n≤16) :
    (opposite i).coefficient n=(-1)^n*i.coefficient n := by
  interval_cases n <;>
    simp only [Data.coefficient,opposite,Data.c0,Data.c1,Data.c2,Data.c3,Data.c4,
      Data.c5,Data.c6,Data.c7,Data.c8,Data.c9,Data.c10,Data.c11,Data.c12,Data.c13,
      Data.c14,Data.c15,Data.c16,second,third,fourth] <;> ring

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
